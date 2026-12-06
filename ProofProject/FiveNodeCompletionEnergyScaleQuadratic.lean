module

public import ProofProject.FiveNodeCompletionSignedChordQuadratic
public import ProofProject.FiveNodeActualFaceDrift

@[expose] public section


/-!
# Quadratic geometric-mean and face-energy errors

The exact same-parity chord identity turns the quadratic signed-chord bound
into a quadratic estimate for the gap between the odd energy and the
geometric-mean multiplier scale. Compact Lipschitz transport across the
completion-face retraction then replaces the odd energy by the five-node intermediate energy.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The odd energy differs from the signed two-block geometric-mean scale
by `O(X_n^2)`. -/
theorem eventually_abs_threeStepOrbit_oddEnergy_sub_geometricScale_le_energyDefect_sq
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      |threeStepOrbitEnergy lam y (2 * n + 1) -
          Real.sqrt (threeStepOrbitEnergy lam y (2 * n) *
            threeStepOrbitEnergy lam y (2 * n + 1))| ≤
        C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨C0, hC0, hchordBound⟩ :=
    eventually_threeStepSameParityChordSq_le_fiveNodeCompletionEnergyDefect_sq
      hblock hnonzero data hneutral
  let C := data.energy / 2 * C0
  have hC : 0 < C := mul_pos (div_pos data.energy_pos (by norm_num)) hC0
  refine ⟨C, hC, ?_⟩
  filter_upwards [hchordBound] with n hn
  let E0 := threeStepOrbitEnergy lam y (2 * n)
  let E1 := threeStepOrbitEnergy lam y (2 * n + 1)
  let S := threeStepSameParityChordSq y (2 * n)
  have hE0pos : 0 < E0 := threeStepOrbit_energy_pos hblock (2 * n)
  have hE1pos : 0 < E1 := threeStepOrbit_energy_pos hblock (2 * n + 1)
  have hmono : Monotone (threeStepOrbitEnergy lam y) :=
    threeStepOrbit_energy_mono hblock
  have hE1H : E1 ≤ data.energy := by
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n + 1, fun m hm ↦ hmono hm⟩
  have hSnonneg : 0 ≤ S := by
    dsimp only [S, threeStepSameParityChordSq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hchord :
      Real.sqrt E1 - Real.sqrt E0 = Real.sqrt E1 / 2 * S := by
    convert threeStep_same_parity_chord
      (hblock (2 * n)) (hblock (2 * n + 1)) using 1 <;>
        simp [E0, E1, S, threeStepOrbitEnergy,
          threeStepSameParityChordSq]
  have hsqrtMul : Real.sqrt (E0 * E1) =
      Real.sqrt E0 * Real.sqrt E1 := Real.sqrt_mul hE0pos.le E1
  have hsqrtE1 : (Real.sqrt E1) ^ 2 = E1 := Real.sq_sqrt hE1pos.le
  have hidentity : E1 - Real.sqrt (E0 * E1) = E1 / 2 * S := by
    rw [hsqrtMul]
    calc
      E1 - Real.sqrt E0 * Real.sqrt E1 =
          Real.sqrt E1 ^ 2 - Real.sqrt E0 * Real.sqrt E1 := by
        rw [hsqrtE1]
      _ = Real.sqrt E1 * (Real.sqrt E1 - Real.sqrt E0) := by ring
      _ = Real.sqrt E1 * (Real.sqrt E1 / 2 * S) := by rw [hchord]
      _ = Real.sqrt E1 ^ 2 / 2 * S := by ring
      _ = E1 / 2 * S := by rw [hsqrtE1]
  have hnonneg : 0 ≤ E1 - Real.sqrt (E0 * E1) := by
    rw [hidentity]
    exact mul_nonneg (div_nonneg hE1pos.le (by norm_num)) hSnonneg
  have hbound : E1 / 2 * S ≤
      data.energy / 2 *
        (C0 * fiveNodeCompletionEnergyDefect data n ^ 2) := by
    exact mul_le_mul
      (div_le_div_of_nonneg_right hE1H (by norm_num))
      (by simpa [S] using hn) hSnonneg
      (div_nonneg data.energy_pos.le (by norm_num))
  rw [abs_of_nonneg hnonneg, hidentity]
  calc
    E1 / 2 * S ≤ data.energy / 2 *
        (C0 * fiveNodeCompletionEnergyDefect data n ^ 2) := hbound
    _ = C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
      dsimp only [C]
      ring

/-- The five-node intermediate energy differs quadratically from
the actual odd energy. This is endpoint-safe because the retraction error
is measured in ambient weights before any coordinate is divided by. -/
theorem eventually_abs_fiveNodeCompletion_faceIntermediateEnergy_sub_oddEnergy_le_energyDefect_sq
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
      |threeStepWeightEnergy mu (threeStepWeightMap mu (w n)) -
          threeStepOrbitEnergy lam y (2 * n + 1)| ≤
        C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let R : ℕ → ι → ℝ := fun n ↦ faceRetraction data.completion (W n)
  obtain ⟨Kout, hKout, hout⟩ :=
    eventually_fiveNodeCompletion_outsideMass_quadratic_for_pseudodefect
      hblock hnonzero data hneutral
  have houtZero : Tendsto
      (fun n ↦ weightOutsideMass data.completion (W n))
      atTop (nhds 0) := by
    simpa [W] using data.even_outside_summable.tendsto_atTop_zero
  have hprob (n : ℕ) : W n ∈ stdSimplex ℝ ι := by
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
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
  obtain ⟨Lmap, hLmap, hmapLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightMap_regularCompact
      lam hdelta henergy
  obtain ⟨LE, hLE, henergyLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightEnergy_regularCompact
      lam hdelta (energy := energy)
  let C0 := 2 * LE * Lmap * Kout
  let C := C0 + 1
  have hC0 : 0 ≤ C0 := by dsimp only [C0]; positivity
  have hC : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  filter_upwards [hout, eventually_ge_atTop N] with n houtN hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have ht := htail k
  have hWR : dist (W (N + k)) (R (N + k)) ≤
      2 * weightOutsideMass data.completion (W (N + k)) := by
    rw [dist_comm]
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob (N + k)).1 (hprob (N + k)).2 (by
        simpa [weightOutsideMass] using ht.1)
  have hmapDist :
      dist (threeStepWeightMap lam (W (N + k)))
          (threeStepWeightMap lam (R (N + k))) ≤
        Lmap * dist (W (N + k)) (R (N + k)) :=
    hmapLip _ ht.2.1.1 _ ht.2.2.1.1
  have henergyDist :
      dist
          (threeStepWeightEnergy lam
            (threeStepWeightMap lam (W (N + k))))
          (threeStepWeightEnergy lam
            (threeStepWeightMap lam (R (N + k)))) ≤
        LE * dist (threeStepWeightMap lam (W (N + k)))
          (threeStepWeightMap lam (R (N + k))) :=
    henergyLip _ ht.2.1.2 _ ht.2.2.1.2
  have hambient :
      |threeStepWeightEnergy lam (threeStepWeightMap lam (R (N + k))) -
          threeStepWeightEnergy lam (threeStepWeightMap lam (W (N + k)))| ≤
        C * fiveNodeCompletionEnergyDefect data (N + k) ^ 2 := by
    have hdistBound :
        dist
            (threeStepWeightEnergy lam (threeStepWeightMap lam (W (N + k))))
            (threeStepWeightEnergy lam (threeStepWeightMap lam (R (N + k)))) ≤
          C0 * fiveNodeCompletionEnergyDefect data (N + k) ^ 2 := by
      calc
        _ ≤ LE * dist (threeStepWeightMap lam (W (N + k)))
            (threeStepWeightMap lam (R (N + k))) := henergyDist
        _ ≤ LE * (Lmap * dist (W (N + k)) (R (N + k))) := by gcongr
        _ ≤ LE * (Lmap *
            (2 * weightOutsideMass data.completion (W (N + k)))) := by gcongr
        _ ≤ LE * (Lmap *
            (2 * (Kout * fiveNodeCompletionEnergyDefect data (N + k) ^ 2))) := by
          gcongr
        _ = C0 * fiveNodeCompletionEnergyDefect data (N + k) ^ 2 := by
          dsimp only [C0]
          ring
    rw [← Real.dist_eq]
    rw [dist_comm]
    exact hdistBound.trans (by
      dsimp only [C]
      nlinarith [sq_nonneg (fiveNodeCompletionEnergyDefect data (N + k))])
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  have hface :
      threeStepWeightEnergy mu (threeStepWeightMap mu (w (N + k))) =
        threeStepWeightEnergy lam (threeStepWeightMap lam (R (N + k))) := by
    rw [threeStepWeightEnergy_orderedCompletionExtension
      hlam data hcard]
    rw [orderedCompletionExtension_threeStepWeightMap,
      orderedCompletionExtension_orderedCompletionRetraction]
  have hactual :
      threeStepWeightEnergy lam (threeStepWeightMap lam (W (N + k))) =
        threeStepOrbitEnergy lam y (2 * (N + k) + 1) := by
    rw [← spectralWeight_eq_threeStepWeightMap (hblock (2 * (N + k))),
      threeStepWeightEnergy_spectralWeight]
    rfl
  simpa only [mu, w, hface, hactual] using hambient

/-- Combining the two quadratic errors, the five-node intermediate
energy may replace the actual geometric-mean multiplier scale in the exact
face cancellation. -/
theorem eventually_abs_fiveNodeCompletion_faceIntermediateEnergy_sub_geometricScale_le_energyDefect_sq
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
      |threeStepWeightEnergy mu (threeStepWeightMap mu (w n)) -
          Real.sqrt (threeStepOrbitEnergy lam y (2 * n) *
            threeStepOrbitEnergy lam y (2 * n + 1))| ≤
        C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨C0, hC0, hface⟩ :=
    eventually_abs_fiveNodeCompletion_faceIntermediateEnergy_sub_oddEnergy_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral
  obtain ⟨C1, hC1, hscale⟩ :=
    eventually_abs_threeStepOrbit_oddEnergy_sub_geometricScale_le_energyDefect_sq
      hblock hnonzero data hneutral
  refine ⟨C0 + C1, add_pos hC0 hC1, ?_⟩
  filter_upwards [hface, hscale] with n hfn hsn
  dsimp only at hfn ⊢
  calc
    |threeStepWeightEnergy
          (orderedCompletionSpectrum hlam data hcard)
          (threeStepWeightMap
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard n)) -
        Real.sqrt (threeStepOrbitEnergy lam y (2 * n) *
          threeStepOrbitEnergy lam y (2 * n + 1))| ≤
      |threeStepWeightEnergy
          (orderedCompletionSpectrum hlam data hcard)
          (threeStepWeightMap
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard n)) -
        threeStepOrbitEnergy lam y (2 * n + 1)| +
      |threeStepOrbitEnergy lam y (2 * n + 1) -
        Real.sqrt (threeStepOrbitEnergy lam y (2 * n) *
          threeStepOrbitEnergy lam y (2 * n + 1))| := by
        simpa using abs_sub_le _ _ _
    _ ≤ C0 * fiveNodeCompletionEnergyDefect data n ^ 2 +
        C1 * fiveNodeCompletionEnergyDefect data n ^ 2 :=
      add_le_add hfn hsn
    _ = (C0 + C1) * fiveNodeCompletionEnergyDefect data n ^ 2 := by ring

end

end ProofProject
