module

public import ProofProject.FiveNodeCompletionEnergyScaleQuadratic

@[expose] public section


/-!
# Quadratic actual-to-face coefficient-point comparison

The completion-face retraction changes the even canonical cubic by the
quadratic outside mass. Its returned odd cubic changes by the same order,
after one compact-Lipschitz weight update, and the signed multiplier scale
is quadratically close to the face intermediate energy. This module gives
all three statements as one coefficient-point estimate.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual two-cubic coefficient point and the exact five-node face
return coefficient point differ by `O(X_n^2)`. -/
theorem eventually_norm_fiveNodeOrbitMultiplierCoefficientPoint_sub_faceReturn_le_energyDefect_sq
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
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pFace : FiveNodeMultiplierCoefficientPoint :=
        ((generalMonicCoefficients 3 mu (w n),
            generalMonicCoefficients 3 mu
              (threeStepWeightMap mu (w n))),
          threeStepWeightEnergy mu (threeStepWeightMap mu (w n)))
      ‖p - pFace‖ ≤ C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let R : ℕ → ι → ℝ := fun n ↦ faceRetraction data.completion (W n)
  let X : ℕ → ℝ := fiveNodeCompletionEnergyDefect data
  have hprob (n : ℕ) : W n ∈ stdSimplex ℝ ι := by
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  have houtZero : Tendsto
      (fun n ↦ weightOutsideMass data.completion (W n))
      atTop (nhds 0) := by
    simpa [W] using data.even_outside_summable.tendsto_atTop_zero
  obtain ⟨delta0, energy0, hdelta0, henergy0, hstrong0⟩ :=
    threeStepOrbit_even_weights_eventually_transitionCompact hblock
  let delta := delta0 / 2
  let energy := energy0 / 2
  have hdelta : 0 < delta := div_pos hdelta0 (by norm_num)
  have henergy : 0 < energy := div_pos henergy0 (by norm_num)
  have hstrong : ∀ᶠ n in atTop,
      W n ∈ threeStepWeightTransitionCompact lam
        (2 * delta) (2 * energy) := by
    have hd : 2 * delta = delta0 := by dsimp only [delta]; ring
    have he : 2 * energy = energy0 := by dsimp only [energy]; ring
    simpa [W, hd, he] using hstrong0
  obtain ⟨N, _Lreturn, _hLreturn, htail⟩ :=
    exists_threeStep_retraction_regular_lipschitz_tail
      hdelta henergy hprob hstrong houtZero
  obtain ⟨Kout, hKout, hout⟩ :=
    eventually_fiveNodeCompletion_outsideMass_quadratic_for_pseudodefect
      hblock hnonzero data hneutral
  obtain ⟨Lmap, hLmap, hmapLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightMap_regularCompact
      lam hdelta henergy
  obtain ⟨Lcoeff, hLcoeff, hcoeffLip⟩ :=
    exists_real_lipschitz_bound_generalMonicCoefficients_three_regularCompact
      lam hdelta (energy := energy)
  obtain ⟨Cscale, hCscale, hscale⟩ :=
    eventually_abs_fiveNodeCompletion_faceIntermediateEnergy_sub_geometricScale_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral
  let Ceven := 2 * Lcoeff * Kout
  let Codd := 2 * Lcoeff * Lmap * Kout
  let C := max (max Ceven Codd) Cscale + 1
  have hCeven : 0 ≤ Ceven := by dsimp only [Ceven]; positivity
  have hCodd : 0 ≤ Codd := by dsimp only [Codd]; positivity
  have hC : 0 < C := by
    dsimp only [C]
    have : 0 ≤ max (max Ceven Codd) Cscale := by positivity
    linarith
  refine ⟨C, hC, ?_⟩
  filter_upwards [hout, hscale, eventually_ge_atTop N] with n houtN hscaleN hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have ht := htail k
  have hWR : dist (W (N + k)) (R (N + k)) ≤
      2 * weightOutsideMass data.completion (W (N + k)) := by
    rw [dist_comm]
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob (N + k)).1 (hprob (N + k)).2 (by
        simpa [weightOutsideMass] using ht.1)
  have hWRsq : dist (W (N + k)) (R (N + k)) ≤
      2 * (Kout * X (N + k) ^ 2) := by
    exact hWR.trans (mul_le_mul_of_nonneg_left (by
      simpa only [W, X] using houtN) (by norm_num))
  have hevenAmbient :
      dist (generalMonicCoefficients 3 lam (W (N + k)))
          (generalMonicCoefficients 3 lam (R (N + k))) ≤
        Ceven * X (N + k) ^ 2 := by
    calc
      _ ≤ Lcoeff * dist (W (N + k)) (R (N + k)) :=
        hcoeffLip _ ht.2.1.1 _ ht.2.2.1.1
      _ ≤ Lcoeff * (2 * (Kout * X (N + k) ^ 2)) :=
        mul_le_mul_of_nonneg_left hWRsq hLcoeff
      _ = Ceven * X (N + k) ^ 2 := by dsimp only [Ceven]; ring
  have hmapAmbient :
      dist (threeStepWeightMap lam (W (N + k)))
          (threeStepWeightMap lam (R (N + k))) ≤
        Lmap * dist (W (N + k)) (R (N + k)) :=
    hmapLip _ ht.2.1.1 _ ht.2.2.1.1
  have hoddAmbient :
      dist
          (generalMonicCoefficients 3 lam
            (threeStepWeightMap lam (W (N + k))))
          (generalMonicCoefficients 3 lam
            (threeStepWeightMap lam (R (N + k)))) ≤
        Codd * X (N + k) ^ 2 := by
    calc
      _ ≤ Lcoeff * dist
          (threeStepWeightMap lam (W (N + k)))
          (threeStepWeightMap lam (R (N + k))) :=
        hcoeffLip _ ht.2.1.2 _ ht.2.2.1.2
      _ ≤ Lcoeff * (Lmap * dist (W (N + k)) (R (N + k))) := by
        gcongr
      _ ≤ Lcoeff * (Lmap * (2 * (Kout * X (N + k) ^ 2))) := by
        gcongr
      _ = Codd * X (N + k) ^ 2 := by dsimp only [Codd]; ring
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  have hevenFace :
      generalMonicCoefficients 3 mu (w (N + k)) =
        generalMonicCoefficients 3 lam (R (N + k)) := by
    rw [generalMonicCoefficients_orderedCompletionExtension
      hlam data hcard]
    rw [orderedCompletionExtension_orderedCompletionRetraction]
  have hoddFace :
      generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w (N + k))) =
        generalMonicCoefficients 3 lam
          (threeStepWeightMap lam (R (N + k))) := by
    rw [generalMonicCoefficients_orderedCompletionExtension
      hlam data hcard]
    rw [orderedCompletionExtension_threeStepWeightMap,
      orderedCompletionExtension_orderedCompletionRetraction]
  have hoddActual :
      threeStepCoefficients lam (y (2 * (N + k) + 1)) =
        generalMonicCoefficients 3 lam
          (threeStepWeightMap lam (W (N + k))) := by
    unfold threeStepCoefficients
    rw [spectralWeight_eq_threeStepWeightMap (hblock (2 * (N + k)))]
  have heven :
      ‖threeStepCoefficients lam (y (2 * (N + k))) -
          generalMonicCoefficients 3 mu (w (N + k))‖ ≤
        Ceven * X (N + k) ^ 2 := by
    simpa [threeStepCoefficients, W, hevenFace, dist_eq_norm] using
      hevenAmbient
  have hodd :
      ‖threeStepCoefficients lam (y (2 * (N + k) + 1)) -
          generalMonicCoefficients 3 mu
            (threeStepWeightMap mu (w (N + k)))‖ ≤
        Codd * X (N + k) ^ 2 := by
    simpa [hoddActual, hoddFace, dist_eq_norm] using hoddAmbient
  have hscale' :
      |Real.sqrt
          (threeStepOrbitEnergy lam y (2 * (N + k)) *
            threeStepOrbitEnergy lam y (2 * (N + k) + 1)) -
        threeStepWeightEnergy mu
          (threeStepWeightMap mu (w (N + k)))| ≤
        Cscale * X (N + k) ^ 2 := by
    dsimp only at hscaleN
    rw [abs_sub_comm]
    simpa only [mu, w, X] using hscaleN
  let p := fiveNodeOrbitMultiplierCoefficientPoint lam y (N + k)
  let pFace : FiveNodeMultiplierCoefficientPoint :=
    ((generalMonicCoefficients 3 mu (w (N + k)),
        generalMonicCoefficients 3 mu
          (threeStepWeightMap mu (w (N + k)))),
      threeStepWeightEnergy mu (threeStepWeightMap mu (w (N + k))))
  have hXsq : 0 ≤ X (N + k) ^ 2 := sq_nonneg _
  have hevenC : Ceven * X (N + k) ^ 2 ≤ C * X (N + k) ^ 2 := by
    gcongr
    exact (le_max_left Ceven Codd).trans
      ((le_max_left (max Ceven Codd) Cscale).trans (by
        dsimp only [C]
        linarith))
  have hoddC : Codd * X (N + k) ^ 2 ≤ C * X (N + k) ^ 2 := by
    gcongr
    exact (le_max_right Ceven Codd).trans
      ((le_max_left (max Ceven Codd) Cscale).trans (by
        dsimp only [C]
        linarith))
  have hscaleC : Cscale * X (N + k) ^ 2 ≤ C * X (N + k) ^ 2 := by
    gcongr
    exact (le_max_right (max Ceven Codd) Cscale).trans (by
      dsimp only [C]
      linarith)
  dsimp only [p, pFace, fiveNodeOrbitMultiplierCoefficientPoint]
  simp only [Prod.sub_def, Prod.norm_def]
  apply max_le
  · apply max_le
    · exact heven.trans hevenC
    · exact hodd.trans hoddC
  · simpa [Real.norm_eq_abs] using hscale'.trans hscaleC

end

end ProofProject
