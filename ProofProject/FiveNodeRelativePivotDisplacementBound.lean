module

public import ProofProject.FiveNodeCompletionConcreteCancellation
public import ProofProject.FiveNodeNodalQuotientBound
public import ProofProject.FiveNodeSignBounds

@[expose] public section


/-!
# Pointwise control of the five-node relative pivot displacement

The collision-safe continued factor normal determines the pivot displacement
through an exact nodal quotient.  Positivity of the current and returned
five-node weights makes the returned cubic energy positive, while the nodal
quotient is controlled by the fixed uniform gap radius.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Filter Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At every node, the relative pivot displacement is bounded by the
collision-safe current factor normal with an explicit coefficient. -/
theorem fiveNode_abs_pivotDisplacement_div_gap_le_currentFactorNormal
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    (alpha : ℝ) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (i : Fin 5) :
    |fiveNodePivotDisplacement mu w /
        (mu i - fiveNodePivot mu w)| ≤
      (fiveNodeUniformGapRadius mu ^ 4 /
          threeStepWeightEnergy mu (threeStepWeightMap mu w)) *
        |fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w| := by
  let theta := fiveNodePivot mu w
  let D := Lagrange.nodal Finset.univ mu
  let v := threeStepWeightMap mu w
  let J := threeStepWeightEnergy mu v
  let delta := fiveNodePivotDisplacement mu w
  let U := fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha w
  let R := fiveNodeUniformGapRadius mu
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv (j : Fin 5) : 0 < v j := by
    dsimp only [v]
    exact threeStepWeightMap_pos (hw j) (heval j) hH
  have hJ : 0 < J := by
    simpa only [J] using
      fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hgap (j : Fin 5) : mu j - theta ≠ 0 := by
    intro hzero
    have hprofile := fiveNode_threeStepWeightMap_reciprocal_profile hmu hw j
    change v j = _ at hprofile
    rw [show mu j - fiveNodePivot mu w = mu j - theta by rfl,
      hzero] at hprofile
    norm_num at hprofile
    exact (hv j).ne' hprofile
  have hD : D.eval theta ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro j hj
    exact (sub_ne_zero.mp (hgap j)).symm
  have hU : U = J * delta / D.eval theta := by
    simpa only [U, J, delta, D, theta, v] using
      fiveNodeContinuedFactorNormalAtCurrentPivot_eq_pivotDisplacement
        hmu alpha hw heval
  have hrelative :
      delta / (mu i - theta) =
        (D.eval theta / (mu i - theta)) / J * U := by
    rw [hU]
    field_simp [hgap i, hD, hJ.ne']
  have hnodal :
      |D.eval theta / (mu i - theta)| ≤ R ^ 4 := by
    simpa only [D, theta, R] using
      fiveNode_abs_nodal_eval_div_gap_le_uniformGapRadius_pow_four
        hmu hw i
  have hscaled :
      |D.eval theta / (mu i - theta)| / J ≤ R ^ 4 / J :=
    (div_le_div_iff_of_pos_right hJ).2 hnodal
  change |delta / (mu i - theta)| ≤ (R ^ 4 / J) * |U|
  rw [hrelative, abs_mul, abs_div, abs_of_pos hJ]
  exact mul_le_mul_of_nonneg_right hscaled (abs_nonneg U)

/-! ## Completion-tail consequences -/

/-- The intermediate energy returned by the ordered completion-face weight
map is eventually bounded below by half of the positive limiting energy. -/
theorem eventually_fiveNodeCompletion_half_energy_le_returnedEnergy
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      data.energy / 2 ≤
        threeStepWeightEnergy mu (threeStepWeightMap mu (w n)) := by
  obtain ⟨C0, hC0, hpoint⟩ :=
    eventually_norm_fiveNodeFaceMultiplierCoefficientPoint_sub_limit_le_energyDefect
      hlam hblock hnonzero data hcard hneutral
  let Xd : ℕ → ℝ := fiveNodeCompletionEnergyDefect data
  have hXtendsto : Tendsto Xd atTop (nhds 0) := by
    have heven := data.energy_tendsto.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hconst : Tendsto (fun _ : ℕ ↦ data.energy) atTop
        (nhds data.energy) := tendsto_const_nhds
    change Tendsto
      (fun n : ℕ ↦ data.energy - threeStepOrbitEnergy lam y (2 * n))
      atTop (nhds 0)
    simpa using hconst.sub heven
  have hscaled : Tendsto (fun n ↦ C0 * Xd n) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hXtendsto
  have hsmall : ∀ᶠ n in atTop, C0 * Xd n < data.energy / 2 :=
    hscaled.eventually
      (eventually_lt_nhds (div_pos data.energy_pos (by norm_num)))
  filter_upwards [hpoint, hsmall] with n hn hnSmall
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  let J := threeStepWeightEnergy mu (threeStepWeightMap mu (w n))
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w n),
        generalMonicCoefficients 3 mu (threeStepWeightMap mu (w n))), J)
  let pStar := fiveNodeLimitMultiplierCoefficientPoint data
  have hn' : ‖pFace - pStar‖ ≤ C0 * Xd n := by
    simpa only [mu, w, J, pFace, pStar, Xd] using hn
  have hcoord0 : ‖(pFace - pStar).2‖ ≤ ‖pFace - pStar‖ :=
    norm_snd_le _
  have hcoord : |J - data.energy| ≤ C0 * Xd n := by
    calc
      |J - data.energy| = ‖(pFace - pStar).2‖ := by
        simp [pFace, pStar, fiveNodeLimitMultiplierCoefficientPoint]
      _ ≤ ‖pFace - pStar‖ := hcoord0
      _ ≤ C0 * Xd n := hn'
  have hclose : |J - data.energy| < data.energy / 2 :=
    hcoord.trans_lt hnSmall
  change data.energy / 2 ≤ J
  have hlower := (abs_lt.mp hclose).1
  linarith

/-- Eventually the ordered completion retraction satisfies the exact
two-block five-node return profile at every node. -/
theorem eventually_fiveNodeCompletion_threeStepWeightReturn_profile
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      ∀ i : Fin 5,
        threeStepWeightReturn mu (w n) i =
          w n i *
              (1 - fiveNodePivotDisplacement mu (w n) /
                (mu i - fiveNodePivot mu (w n))) ^ 2 /
            fiveNodeReturnNormalization mu (w n) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard n i
  have hsum (n : ℕ) : ∑ i : Fin 5, w n i = 1 :=
    (orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by norm_num) n).2
  filter_upwards
      [data.eventually_ordered_retraction_current_map_eval_ne_zero
        hlam hblock hcard] with n hn
  simpa only [mu, w] using (fun i : Fin 5 ↦
    fiveNode_threeStepWeightReturn_profile hmu (hw n) (hsum n) hn.1 i)

/-- Along an ordered completion retraction with a signed-neutral mode, every
relative pivot displacement is `O` of the completion energy defect,
uniformly over the five nodes. -/
theorem eventually_fiveNodeCompletion_abs_pivotDisplacement_div_gap_le_energyDefect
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
      ∀ i : Fin 5,
        |fiveNodePivotDisplacement mu (w n) /
          (mu i - fiveNodePivot mu (w n))| ≤
            K * fiveNodeCompletionEnergyDefect data n := by
  obtain ⟨K0, hK0, hnormal⟩ :=
    eventually_abs_fiveNodeCompletion_continuedCurrentNormal_le_energyDefect
      hlam hblock hnonzero data hcard hneutral hfactor
  have henergy :=
    eventually_fiveNodeCompletion_half_energy_le_returnedEnergy
      hlam hblock hnonzero data hcard hneutral
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  let Xd : ℕ → ℝ := fiveNodeCompletionEnergyDefect data
  let R := fiveNodeUniformGapRadius mu
  let C0 := 2 * R ^ 4 / data.energy
  let K := C0 * K0
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard n i
  have hR : 0 < R := by
    simpa only [R] using fiveNodeUniformGapRadius_pos mu
  have hC0 : 0 < C0 := by
    dsimp only [C0]
    exact div_pos (mul_pos (by norm_num) (pow_pos hR 4)) data.energy_pos
  have hK : 0 < K := by
    dsimp only [K]
    exact mul_pos hC0 hK0
  refine ⟨K, hK, ?_⟩
  filter_upwards
      [hnormal, henergy,
        data.eventually_ordered_retraction_current_map_eval_ne_zero
          hlam hblock hcard] with n hn hnEnergy hnEval
  change ∀ i : Fin 5,
    |fiveNodePivotDisplacement mu (w n) /
      (mu i - fiveNodePivot mu (w n))| ≤ K * Xd n
  intro i
  let U := fiveNodeContinuedFactorNormalAtCurrentPivot mu alpha (w n)
  let J := threeStepWeightEnergy mu (threeStepWeightMap mu (w n))
  have hn' : |U| ≤ K0 * Xd n := by
    simpa only [mu, w, U, Xd] using hn
  have hnEnergy' : data.energy / 2 ≤ J := by
    simpa only [mu, w, J] using hnEnergy
  have hJ : 0 < J :=
    (div_pos data.energy_pos (by norm_num)).trans_le hnEnergy'
  have hpoint :=
    fiveNode_abs_pivotDisplacement_div_gap_le_currentFactorNormal
      hmu alpha (hw n) hnEval.1 i
  have hcoefficient : R ^ 4 / J ≤ C0 := by
    apply (div_le_iff₀ hJ).2
    calc
      R ^ 4 = C0 * (data.energy / 2) := by
        dsimp only [C0]
        field_simp [data.energy_pos.ne']
      _ ≤ C0 * J :=
        mul_le_mul_of_nonneg_left hnEnergy' hC0.le
  calc
    |fiveNodePivotDisplacement mu (w n) /
        (mu i - fiveNodePivot mu (w n))| ≤
        (R ^ 4 / J) * |U| := by
      simpa only [R, J, U] using hpoint
    _ ≤ C0 * |U| :=
      mul_le_mul_of_nonneg_right hcoefficient (abs_nonneg U)
    _ ≤ C0 * (K0 * Xd n) :=
      mul_le_mul_of_nonneg_left hn' hC0.le
    _ = K * Xd n := by
      dsimp only [K]
      ring

/-- The exact returned-pivot increment equals twice the current pivot
displacement up to `O` of the squared completion energy defect. -/
theorem eventually_fiveNodeCompletion_abs_returnedPivotIncrement_sub_two_displacement_le_energyDefect_sq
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
      |(fiveNodePivot mu (threeStepWeightReturn mu (w n)) -
            fiveNodePivot mu (w n)) -
          2 * fiveNodePivotDisplacement mu (w n)| ≤
        K * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨Krel, hKrel, hrelative⟩ :=
    eventually_fiveNodeCompletion_abs_pivotDisplacement_div_gap_le_energyDefect
      hlam hblock hnonzero data hcard hneutral hfactor
  have hprofile :=
    eventually_fiveNodeCompletion_threeStepWeightReturn_profile
      hlam hblock hnonzero data hcard
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  let Xd : ℕ → ℝ := fiveNodeCompletionEnergyDefect data
  let R := fiveNodeUniformGapRadius mu
  let Kdelta := Krel * R
  let K := Krel * Kdelta
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard n i
  have hR : 0 < R := by
    simpa only [R] using fiveNodeUniformGapRadius_pos mu
  have hKdelta : 0 < Kdelta := by
    dsimp only [Kdelta]
    exact mul_pos hKrel hR
  have hXtendsto : Tendsto Xd atTop (nhds 0) := by
    have heven := data.energy_tendsto.comp
      (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
    have hconst : Tendsto (fun _ : ℕ ↦ data.energy) atTop
        (nhds data.energy) := tendsto_const_nhds
    change Tendsto
      (fun n : ℕ ↦ data.energy - threeStepOrbitEnergy lam y (2 * n))
      atTop (nhds 0)
    simpa using hconst.sub heven
  have hscaled : Tendsto (fun n ↦ Krel * Xd n) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hXtendsto
  have hsmall : ∀ᶠ n in atTop, Krel * Xd n ≤ 1 / 2 :=
    (hscaled.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ hn ↦ hn.le
  have hK : 0 < K := by
    dsimp only [K]
    exact mul_pos hKrel hKdelta
  refine ⟨K, hK, ?_⟩
  filter_upwards
      [hrelative, hprofile, hsmall,
        data.eventually_ordered_retraction_current_map_eval_ne_zero
          hlam hblock hcard] with n hnRelative hnProfile hnSmall hnEval
  let theta := fiveNodePivot mu (w n)
  let delta := fiveNodePivotDisplacement mu (w n)
  let v := threeStepWeightMap mu (w n)
  let wplus := threeStepWeightReturn mu (w n)
  have hH : 0 < threeStepWeightEnergy mu (w n) :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu (hw n)
  have hv (i : Fin 5) : 0 < v i := by
    dsimp only [v]
    exact threeStepWeightMap_pos (hw n i) (hnEval.1 i) hH
  have hJ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hwplus (i : Fin 5) : 0 < wplus i := by
    dsimp only [wplus, threeStepWeightReturn]
    exact threeStepWeightMap_pos (hv i) (hnEval.2 i) hJ
  have hgap (i : Fin 5) : mu i - theta ≠ 0 := by
    intro hzero
    have hrec :=
      fiveNode_threeStepWeightMap_reciprocal_profile hmu (hw n) i
    change v i = _ at hrec
    rw [show mu i - fiveNodePivot mu (w n) = mu i - theta by rfl,
      hzero] at hrec
    norm_num at hrec
    exact (hv i).ne' hrec
  have hB :
      fiveNodeMomentCurvature mu (w n) theta ≠ 0 := by
    apply ne_of_gt
    have hterm (i : Fin 5) :
        0 < w n i / (mu i - theta) ^ 2 :=
      div_pos (hw n i) (sq_pos_of_ne_zero (hgap i))
    dsimp only [fiveNodeMomentCurvature]
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le)
        (Finset.mem_univ 0))
  have hnRelative' (i : Fin 5) :
      |delta / (mu i - theta)| ≤ Krel * Xd n := by
    simpa only [mu, w, theta, delta, Xd] using hnRelative i
  have hnProfile' (i : Fin 5) :
      wplus i = w n i *
          (1 - delta / (mu i - theta)) ^ 2 /
        fiveNodeReturnNormalization mu (w n) := by
    simpa only [mu, w, theta, delta, wplus] using hnProfile i
  have hX : 0 ≤ Xd n := by
    dsimp only [Xd, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hgapBound : |mu 0 - theta| ≤ R := by
    simpa only [theta, R, abs_sub_comm] using
      (fiveNode_abs_gap_lt_uniformGapRadius hmu (hw n) 0).le
  have hdeltaEq :
      delta = (delta / (mu 0 - theta)) * (mu 0 - theta) := by
    field_simp [hgap 0]
  have hnDelta' : |delta| ≤ Kdelta * Xd n := by
    rw [hdeltaEq, abs_mul]
    calc
      |delta / (mu 0 - theta)| * |mu 0 - theta| ≤
          (Krel * Xd n) * R :=
        mul_le_mul (hnRelative' 0) hgapBound (abs_nonneg _)
          (mul_nonneg hKrel.le hX)
      _ = Kdelta * Xd n := by
        dsimp only [Kdelta]
        ring
  have herror :=
    fiveNode_abs_returnedPivotIncrement_sub_two_displacement_le
      (lam := mu) (w := w n) (wplus := wplus)
      hmu (hw n) hwplus hgap hB hnProfile' hnSmall hnRelative'
  change
    |(fiveNodePivot mu wplus - fiveNodePivot mu (w n)) - 2 * delta| ≤
      K * Xd n ^ 2
  calc
    |(fiveNodePivot mu wplus - fiveNodePivot mu (w n)) - 2 * delta| ≤
        (Krel * Xd n) * |delta| := herror
    _ ≤ (Krel * Xd n) * (Kdelta * Xd n) :=
      mul_le_mul_of_nonneg_left hnDelta'
        (mul_nonneg hKrel.le hX)
    _ = K * Xd n ^ 2 := by
      dsimp only [K]
      ring

/-- The absolute five-node pivot displacement is `O` of the completion
energy defect.  One relative displacement is multiplied by its uniformly
bounded pivot gap. -/
theorem eventually_fiveNodeCompletion_abs_pivotDisplacement_le_energyDefect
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
      |fiveNodePivotDisplacement mu (w n)| ≤
        K * fiveNodeCompletionEnergyDefect data n := by
  obtain ⟨K0, hK0, hrelative⟩ :=
    eventually_fiveNodeCompletion_abs_pivotDisplacement_div_gap_le_energyDefect
      hlam hblock hnonzero data hcard hneutral hfactor
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  let Xd : ℕ → ℝ := fiveNodeCompletionEnergyDefect data
  let R := fiveNodeUniformGapRadius mu
  let K := K0 * R
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard n i
  have hR : 0 < R := by
    simpa only [R] using fiveNodeUniformGapRadius_pos mu
  have hK : 0 < K := by
    dsimp only [K]
    exact mul_pos hK0 hR
  refine ⟨K, hK, ?_⟩
  filter_upwards
      [hrelative,
        data.eventually_ordered_retraction_current_map_eval_ne_zero
          hlam hblock hcard] with n hn hnEval
  let theta := fiveNodePivot mu (w n)
  let delta := fiveNodePivotDisplacement mu (w n)
  let v := threeStepWeightMap mu (w n)
  have hH : 0 < threeStepWeightEnergy mu (w n) :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu (hw n)
  have hv (i : Fin 5) : 0 < v i := by
    dsimp only [v]
    exact threeStepWeightMap_pos (hw n i) (hnEval.1 i) hH
  have hgap : mu 0 - theta ≠ 0 := by
    intro hzero
    have hprofile :=
      fiveNode_threeStepWeightMap_reciprocal_profile hmu (hw n) 0
    change v 0 = _ at hprofile
    rw [show mu 0 - fiveNodePivot mu (w n) = mu 0 - theta by rfl,
      hzero] at hprofile
    norm_num at hprofile
    exact (hv 0).ne' hprofile
  have hrelative' : |delta / (mu 0 - theta)| ≤ K0 * Xd n := by
    simpa only [mu, w, theta, delta, Xd] using hn (0 : Fin 5)
  have hgapBound : |mu 0 - theta| ≤ R := by
    simpa only [theta, R, abs_sub_comm] using
      (fiveNode_abs_gap_lt_uniformGapRadius hmu (hw n) 0).le
  have hX : 0 ≤ Xd n := by
    dsimp only [Xd, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hdelta :
      delta = (delta / (mu 0 - theta)) * (mu 0 - theta) := by
    field_simp [hgap]
  change |delta| ≤ K * Xd n
  rw [hdelta, abs_mul]
  calc
    |delta / (mu 0 - theta)| * |mu 0 - theta| ≤
        (K0 * Xd n) * R :=
      mul_le_mul hrelative' hgapBound (abs_nonneg _)
        (mul_nonneg hK0.le hX)
    _ = K * Xd n := by
      dsimp only [K]
      ring

end

end ProofProject
