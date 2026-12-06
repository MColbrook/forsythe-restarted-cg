module

public import ProofProject.FiveNodeCompletionMovingFactorRoot
public import ProofProject.FiveNodeCompletionActualMultiplierExpansion
public import ProofProject.FiveNodeCompletionOutsideMassQuadratic
public import ProofProject.ThreeStepCompletionExactReturnLimits

@[expose] public section


/-!
# Quadratic five-node completion pseudo-defect

In the nonempty-neutral branch, the mass outside the five-node completion
face is quadratic in the remaining energy defect. This file transports that
rate through the compact Lipschitz retraction estimate. The
result is the orbit-to-exact-face-return bridge needed by the cancellation: the ordered completion pseudo-orbit misses the five-node return by `O(X_n^2)`.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With a signed-neutral completion mode present, the ordered five-node
retraction has a pseudo-orbit defect bounded by the square of the remaining
even energy defect. -/
theorem eventually_fiveNodeCompletion_ordered_retraction_pseudodefect_le_energyDefect_sq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      dist
          (orderedCompletionRetraction hlam data hcard (n + 1))
          (threeStepWeightReturn
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard n)) ≤
        C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let w : ℕ → Fin 5 → ℝ :=
    orderedCompletionRetraction hlam data hcard
  let X : ℕ → ℝ := fiveNodeCompletionEnergyDefect data
  have hprob (n : ℕ) : W n ∈ stdSimplex ℝ ι := by
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  have hreturn (n : ℕ) : W (n + 1) = threeStepWeightReturn lam (W n) := by
    dsimp only [W]
    simpa [Nat.mul_add, Nat.add_assoc] using
      threeStepOrbit_weight_return hblock (2 * n)
  have houtZero : Tendsto
      (fun n ↦ weightOutsideMass data.completion (W n))
      atTop (nhds 0) := by
    simpa only [W] using data.even_outside_summable.tendsto_atTop_zero
  obtain ⟨N, L, hL, htail⟩ :=
    threeStepOrbit_even_face_eventually_uniform_lipschitz
      hblock (S := data.completion) houtZero
  have hregular : ∀ᶠ n in atTop,
      weightOutsideMass data.completion (W n) ≤ 1 / 2 ∧
        dist (threeStepWeightReturn lam (W n))
            (threeStepWeightReturn lam
              (faceRetraction data.completion (W n))) ≤
          L * dist (W n) (faceRetraction data.completion (W n)) := by
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa only [W, Nat.add_comm] using htail k
  obtain ⟨K, hK, hout⟩ :=
    eventually_fiveNodeCompletion_outsideMass_quadratic_for_pseudodefect
      hblock hnonzero data hneutral
  have hout' : ∀ᶠ n in atTop,
      weightOutsideMass data.completion (W n) ≤ K * X n ^ 2 := by
    simpa only [W, X] using hout
  have houtSucc : ∀ᶠ n in atTop,
      weightOutsideMass data.completion (W (n + 1)) ≤
        K * X (n + 1) ^ 2 :=
    (tendsto_add_atTop_nat 1).eventually hout'
  have hhalf : ∀ᶠ n in atTop,
      weightOutsideMass data.completion (W n) ≤ 1 / 2 :=
    (houtZero.eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
        fun _ hn ↦ hn.le
  have hhalfSucc : ∀ᶠ n in atTop,
      weightOutsideMass data.completion (W (n + 1)) ≤ 1 / 2 :=
    (tendsto_add_atTop_nat 1).eventually hhalf
  have henergyLe (n : ℕ) :
      threeStepOrbitEnergy lam y (2 * n) ≤ data.energy := by
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hXnonneg (n : ℕ) : 0 ≤ X n := by
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    exact sub_nonneg.mpr (henergyLe n)
  have hXstep (n : ℕ) : X (n + 1) ≤ X n := by
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    have hmono := threeStepOrbit_energy_mono hblock
      (show 2 * n ≤ 2 * (n + 1) by omega)
    linarith
  let C := 2 * K * (1 + L)
  have hC : 0 < C := by
    dsimp only [C]
    exact mul_pos (mul_pos (by norm_num) hK) (by linarith)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hregular, hout', houtSucc, hhalfSucc] with
      n hreg houtn houtn1 hhalfN1
  have hret (k : ℕ) (hk : weightOutsideMass data.completion (W k) ≤ 1 / 2) :
      dist (faceRetraction data.completion (W k)) (W k) ≤
        2 * weightOutsideMass data.completion (W k) := by
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob k).1 (hprob k).2 (by
        simpa [weightOutsideMass] using hk)
  have hambient :
      dist (faceRetraction data.completion (W (n + 1)))
          (threeStepWeightReturn lam
            (faceRetraction data.completion (W n))) ≤
        2 * weightOutsideMass data.completion (W (n + 1)) +
          2 * L * weightOutsideMass data.completion (W n) := by
    have hmapActual :
        dist (W (n + 1))
            (threeStepWeightReturn lam
              (faceRetraction data.completion (W n))) ≤
          L * (2 * weightOutsideMass data.completion (W n)) := by
      rw [hreturn n]
      exact hreg.2.trans
        (mul_le_mul_of_nonneg_left (by
          simpa only [dist_comm] using hret n hreg.1) hL)
    calc
      dist (faceRetraction data.completion (W (n + 1)))
          (threeStepWeightReturn lam
            (faceRetraction data.completion (W n))) ≤
        dist (faceRetraction data.completion (W (n + 1))) (W (n + 1)) +
          dist (W (n + 1))
            (threeStepWeightReturn lam
              (faceRetraction data.completion (W n))) :=
        dist_triangle _ _ _
      _ ≤ 2 * weightOutsideMass data.completion (W (n + 1)) +
          L * (2 * weightOutsideMass data.completion (W n)) :=
        add_le_add (hret (n + 1) hhalfN1) hmapActual
      _ = 2 * weightOutsideMass data.completion (W (n + 1)) +
          2 * L * weightOutsideMass data.completion (W n) := by ring
  let e : Fin 5 ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  let wn := w n
  let wn1 := w (n + 1)
  let ret := threeStepWeightReturn
    (orderedCompletionSpectrum hlam data hcard) wn
  have hrestrict := dist_orderedCompletionRestriction_le
    hlam data hcard
    (orderedCompletionExtension hlam data hcard wn1)
    (orderedCompletionExtension hlam data hcard ret)
  have hleft :
      (fun j : Fin 5 ↦
          orderedCompletionExtension hlam data hcard wn1 (e j)) = wn1 := by
    funext j
    exact orderedCompletionExtension_orderedIndex
      hlam data hcard wn1 j
  have hright :
      (fun j : Fin 5 ↦
          orderedCompletionExtension hlam data hcard ret (e j)) = ret := by
    funext j
    exact orderedCompletionExtension_orderedIndex
      hlam data hcard ret j
  rw [hleft, hright] at hrestrict
  have hordered : dist wn1 ret ≤
      2 * weightOutsideMass data.completion (W (n + 1)) +
        2 * L * weightOutsideMass data.completion (W n) := by
    calc
      dist wn1 ret ≤
          dist (orderedCompletionExtension hlam data hcard wn1)
            (orderedCompletionExtension hlam data hcard ret) := hrestrict
      _ = dist (faceRetraction data.completion (W (n + 1)))
          (threeStepWeightReturn lam
            (faceRetraction data.completion (W n))) := by
        rw [orderedCompletionExtension_threeStepWeightReturn,
          orderedCompletionExtension_orderedCompletionRetraction,
          orderedCompletionExtension_orderedCompletionRetraction]
      _ ≤ _ := hambient
  have hXsq : X (n + 1) ^ 2 ≤ X n ^ 2 := by
    nlinarith [hXnonneg n, hXnonneg (n + 1), hXstep n]
  change dist (w (n + 1))
      (threeStepWeightReturn
        (orderedCompletionSpectrum hlam data hcard) (w n)) ≤
    C * X n ^ 2
  calc
    _ ≤ 2 * weightOutsideMass data.completion (W (n + 1)) +
        2 * L * weightOutsideMass data.completion (W n) := hordered
    _ ≤ 2 * (K * X (n + 1) ^ 2) + 2 * L * (K * X n ^ 2) := by
      gcongr
    _ ≤ 2 * (K * X n ^ 2) + 2 * L * (K * X n ^ 2) := by
      gcongr
    _ = C * X n ^ 2 := by
      dsimp only [C]
      ring

/-- The actual moving-pivot increment differs from the increment of the
five-node return by the same quadratic energy-defect scale. This is
the precise replacement of the pseudo-orbit root shear by the exact root shear. -/
theorem eventually_fiveNodeCompletion_movingPivotIncrement_sub_faceReturn_le_energyDefect_sq
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      let theta := fiveNodeCompletionMovingPivot hlam data hcard
      |(theta (n + 1) - theta n) -
          (fiveNodeCurrentRecoveryPivot mu
              (threeStepWeightReturn mu (w n)) -
            fiveNodeCurrentRecoveryPivot mu (w n))| ≤
        C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let theta := fiveNodeCompletionMovingPivot hlam data hcard
  let X := fiveNodeCompletionEnergyDefect data
  obtain ⟨C0, hC0, hpseudo⟩ :=
    eventually_fiveNodeCompletion_ordered_retraction_pseudodefect_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral
  obtain ⟨delta, energy, hdelta, henergy, htransition⟩ :=
    data.exists_eventually_ordered_retraction_and_return_transitionCompact
      hlam hblock hcard
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_fiveNodeCurrentRecoveryPivot_regularCompact
      mu (orderedCompletionSpectrum_strictMono hlam data hcard).injective
      hdelta henergy
  have hcurrentSucc : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightTransitionCompact mu delta energy :=
    (tendsto_add_atTop_nat 1).eventually
      (htransition.mono fun _ hn ↦ hn.1)
  let C := (L + 1) * C0
  have hC : 0 < C := mul_pos (by linarith) hC0
  refine ⟨C, hC, ?_⟩
  filter_upwards [hpseudo, htransition, hcurrentSucc] with n hpn hn hn1
  let returned := threeStepWeightReturn mu (w n)
  have hpivotDist :
      dist (fiveNodeCurrentRecoveryPivot mu (w (n + 1)))
          (fiveNodeCurrentRecoveryPivot mu returned) ≤
        L * dist (w (n + 1)) returned :=
    hLip (w (n + 1)) hn1.1 returned hn.2.1
  have hpivotAbs :
      |fiveNodeCurrentRecoveryPivot mu (w (n + 1)) -
          fiveNodeCurrentRecoveryPivot mu returned| ≤
        L * (C0 * X n ^ 2) := by
    calc
      _ = dist (fiveNodeCurrentRecoveryPivot mu (w (n + 1)))
          (fiveNodeCurrentRecoveryPivot mu returned) := by
        rw [Real.dist_eq]
      _ ≤ L * dist (w (n + 1)) returned := hpivotDist
      _ ≤ L * (C0 * X n ^ 2) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [mu, w, returned, X] using hpn) hL
  have hXnonneg : 0 ≤ X n := by
    dsimp only [X, fiveNodeCompletionEnergyDefect]
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ threeStepOrbit_energy_mono hblock hm⟩
  have hscale : L * (C0 * X n ^ 2) ≤ C * X n ^ 2 := by
    dsimp only [C]
    nlinarith [sq_nonneg (X n), hC0.le]
  have hmain := hpivotAbs.trans hscale
  change
    |(theta (n + 1) - theta n) -
        (fiveNodeCurrentRecoveryPivot mu returned -
          fiveNodeCurrentRecoveryPivot mu (w n))| ≤ C * X n ^ 2
  have htheta (k : ℕ) : theta k =
      fiveNodeCurrentRecoveryPivot mu (w k) := rfl
  rw [htheta (n + 1), htheta n]
  simpa only [sub_sub_sub_cancel_right] using hmain

end

end ProofProject
