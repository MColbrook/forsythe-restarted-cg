module

public import ProofProject.FiveNodeCompletionCancellationError
public import ProofProject.FiveNodeRelativePivotDisplacementBound

@[expose] public section


/-!
# The concrete five-node moving-root shear

The exact face return moves the recovered pivot by twice the reciprocal
pivot displacement to first order.  The collision-safe factor identity
converts that displacement into the current affine normal.  This file
combines the two facts, including the actual-to-face pseudo-orbit error and
the replacement of the returned face energy by its positive limit.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual completion pivot increment differs by `O(X_n^2)` from the
root shear used in the exact cancellation. -/
theorem
    eventually_fiveNodeCompletion_movingPivotIncrement_sub_continuedRootModel_le_energyDefect_sq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      let theta := fiveNodeCompletionMovingPivot hlam data hcard
      let D := Lagrange.nodal Finset.univ mu
      let a := -fiveNodeContinuedFactorNormalAtCurrentPivot
        mu alpha (w n)
      |(theta (n + 1) - theta n) -
          (-2 * D.eval (theta n) / data.energy * a)| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨Kpseudo, hKpseudo, hpseudo⟩ :=
    eventually_fiveNodeCompletion_movingPivotIncrement_sub_faceReturn_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral
  obtain ⟨Kreturn, hKreturn, hreturn⟩ :=
    eventually_fiveNodeCompletion_abs_returnedPivotIncrement_sub_two_displacement_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral hfactor
  obtain ⟨Kdelta, hKdelta, hdelta⟩ :=
    eventually_fiveNodeCompletion_abs_pivotDisplacement_le_energyDefect
      hlam hblock hnonzero data hcard hneutral hfactor
  obtain ⟨Kenergy, hKenergy, henergy⟩ :=
    eventually_norm_fiveNodeFaceMultiplierCoefficientPoint_sub_limit_le_energyDefect
      hlam hblock hnonzero data hcard hneutral
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let Xd : ℕ → ℝ := fiveNodeCompletionEnergyDefect data
  let Kmodel := 2 * Kdelta * Kenergy / data.energy
  let K := Kpseudo + Kreturn + Kmodel
  have hKmodel : 0 < Kmodel := by
    dsimp only [Kmodel]
    exact div_pos
      (mul_pos (mul_pos (by norm_num) hKdelta) hKenergy)
      data.energy_pos
  have hK : 0 < K := by
    dsimp only [K]
    linarith
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard n i
  refine ⟨K, hK, ?_⟩
  filter_upwards
      [hpseudo, hreturn, hdelta, henergy,
        data.eventually_ordered_retraction_current_map_eval_ne_zero
          hlam hblock hcard] with n hnPseudo hnReturn hnDelta hnEnergy hnEval
  let v := threeStepWeightMap mu (w n)
  let J := threeStepWeightEnergy mu v
  let delta := fiveNodePivotDisplacement mu (w n)
  let D := Lagrange.nodal Finset.univ mu
  let U := fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha (w n)
  let a := -U
  let returned := threeStepWeightReturn mu (w n)
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu v), J)
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  have hv (i : Fin 5) : 0 < v i := by
    dsimp only [v]
    exact threeStepWeightMap_pos (hw n i) (hnEval.1 i)
      (fiveNode_threeStepWeightEnergy_pos_of_positive hmu (hw n))
  have hreturned (i : Fin 5) : 0 < returned i := by
    dsimp only [returned, threeStepWeightReturn]
    exact threeStepWeightMap_pos (hv i) (hnEval.2 i)
      (fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv)
  have htheta : theta n = fiveNodePivot mu (w n) := by
    simpa only [theta, mu, w] using
      fiveNodeCompletionMovingPivot_eq_pivot hlam hnonzero data hcard n
  have hfaceCurrent :
      fiveNodeCurrentRecoveryPivot mu (w n) = fiveNodePivot mu (w n) :=
    fiveNodeCurrentRecoveryPivot_eq_pivot hmu (hw n)
  have hfaceReturned :
      fiveNodeCurrentRecoveryPivot mu returned = fiveNodePivot mu returned :=
    fiveNodeCurrentRecoveryPivot_eq_pivot hmu hreturned
  have hnPseudo' :
      |(theta (n + 1) - theta n) -
          (fiveNodePivot mu returned - fiveNodePivot mu (w n))| ≤
        Kpseudo * Xd n ^ 2 := by
    simpa only [mu, w, theta, returned, Xd, hfaceCurrent,
      hfaceReturned] using hnPseudo
  have hnReturn' :
      |(fiveNodePivot mu returned - fiveNodePivot mu (w n)) -
          2 * delta| ≤ Kreturn * Xd n ^ 2 := by
    simpa only [mu, w, returned, delta, Xd] using hnReturn
  have hnDelta' : |delta| ≤ Kdelta * Xd n := by
    simpa only [mu, w, delta, Xd] using hnDelta
  have hnEnergy' : ‖pFace - pStar‖ ≤ Kenergy * Xd n := by
    simpa only [mu, w, v, J, pFace, pStar, Xd] using hnEnergy
  have hJclose : |J - data.energy| ≤ Kenergy * Xd n := by
    calc
      |J - data.energy| = ‖(pFace - pStar).2‖ := by
        simp [pFace, pStar, fiveNodeLimitMultiplierCoefficientPoint]
      _ ≤ ‖pFace - pStar‖ := norm_snd_le _
      _ ≤ Kenergy * Xd n := hnEnergy'
  have hgap (i : Fin 5) : mu i - fiveNodePivot mu (w n) ≠ 0 := by
    intro hzero
    have hprofile := fiveNode_threeStepWeightMap_reciprocal_profile
      hmu (hw n) i
    change v i = _ at hprofile
    rw [hzero] at hprofile
    norm_num at hprofile
    exact (hv i).ne' hprofile
  have hD : D.eval (fiveNodePivot mu (w n)) ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i hi
    exact (sub_ne_zero.mp (hgap i)).symm
  have hU : U = J * delta / D.eval (fiveNodePivot mu (w n)) := by
    simpa only [U, J, delta, D, v] using
      fiveNodeContinuedFactorNormalAtCurrentPivot_eq_pivotDisplacement
        hmu alpha (hw n) hnEval.1
  have hmodel :
      -2 * D.eval (theta n) / data.energy * a =
        2 * J / data.energy * delta := by
    rw [htheta]
    dsimp only [a]
    rw [hU]
    field_simp [hD, data.energy_pos.ne']
  have hX : 0 ≤ Xd n := by
    dsimp only [Xd, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hmodelError :
      |2 * delta - 2 * J / data.energy * delta| ≤
        Kmodel * Xd n ^ 2 := by
    have hrewrite :
        2 * delta - 2 * J / data.energy * delta =
          (2 / data.energy) * delta * (data.energy - J) := by
      field_simp [data.energy_pos.ne']
    have htwo : 0 < (2 : ℝ) / data.energy :=
      div_pos (by norm_num) data.energy_pos
    rw [hrewrite, abs_mul, abs_mul, abs_of_pos htwo, abs_sub_comm]
    calc
      2 / data.energy * |delta| * |J - data.energy| ≤
          2 / data.energy * (Kdelta * Xd n) *
            (Kenergy * Xd n) := by
        gcongr
      _ = Kmodel * Xd n ^ 2 := by
        dsimp only [Kmodel]
        ring
  change
    |(theta (n + 1) - theta n) -
        (-2 * D.eval (theta n) / data.energy * a)| ≤ K * Xd n ^ 2
  rw [hmodel]
  calc
    |(theta (n + 1) - theta n) - 2 * J / data.energy * delta| =
        |((theta (n + 1) - theta n) -
            (fiveNodePivot mu returned - fiveNodePivot mu (w n))) +
          ((fiveNodePivot mu returned - fiveNodePivot mu (w n)) -
            2 * delta) +
          (2 * delta - 2 * J / data.energy * delta)| := by
      congr 1
      ring
    _ ≤
        |(theta (n + 1) - theta n) -
            (fiveNodePivot mu returned - fiveNodePivot mu (w n))| +
          |(fiveNodePivot mu returned - fiveNodePivot mu (w n)) -
            2 * delta| +
          |2 * delta - 2 * J / data.energy * delta| := by
      calc
        |((theta (n + 1) - theta n) -
              (fiveNodePivot mu returned - fiveNodePivot mu (w n))) +
            ((fiveNodePivot mu returned - fiveNodePivot mu (w n)) -
              2 * delta) +
            (2 * delta - 2 * J / data.energy * delta)| ≤
            |((theta (n + 1) - theta n) -
                (fiveNodePivot mu returned - fiveNodePivot mu (w n))) +
              ((fiveNodePivot mu returned - fiveNodePivot mu (w n)) -
                2 * delta)| +
              |2 * delta - 2 * J / data.energy * delta| :=
          abs_add_le _ _
        _ ≤
            (|(theta (n + 1) - theta n) -
                (fiveNodePivot mu returned - fiveNodePivot mu (w n))| +
              |(fiveNodePivot mu returned - fiveNodePivot mu (w n)) -
                2 * delta|) +
              |2 * delta - 2 * J / data.energy * delta| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ ≤ Kpseudo * Xd n ^ 2 + Kreturn * Xd n ^ 2 +
          Kmodel * Xd n ^ 2 := by
      exact add_le_add (add_le_add hnPseudo' hnReturn') hmodelError
    _ = K * Xd n ^ 2 := by
      dsimp only [K]
      ring

end

end ProofProject
