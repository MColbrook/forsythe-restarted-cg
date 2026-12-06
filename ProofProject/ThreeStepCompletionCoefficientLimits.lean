module

public import ProofProject.ThreeStepCompletionReindexDynamics
public import ProofProject.CompactLipschitz

@[expose] public section


/-!
# Cubic coefficient limits on an ordered completion retraction

The normalized completion-face weights are asymptotic to the true even
squared weights.  On one regular compact set the monic cubic coefficients
are uniformly Lipschitz, so the ordered retraction inherits the already
known even coefficient limit.  This is the pointwise regularity input for
constructing exact local return chains over a summably perturbed completion
pseudo-orbit; it makes no exact-orbit assertion about that retraction.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On a compact determinant-safe set the monic cubic coefficient map has a
single real Lipschitz constant. -/
theorem exists_real_lipschitz_bound_generalMonicCoefficients_three_regularCompact
    (lam : ι → ℝ) {delta energy : ℝ} (hdelta : 0 < delta) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ threeStepWeightRegularCompact lam delta energy,
        ∀ v ∈ threeStepWeightRegularCompact lam delta energy,
          dist (generalMonicCoefficients 3 lam w)
              (generalMonicCoefficients 3 lam v) ≤ L * dist w v := by
  apply compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_threeStepWeightRegularCompact lam hdelta)
  intro w hw
  exact (contDiffAt_generalMonicCoefficients_three lam
    (threeStepWeightRegularCompact_det_ne hdelta hw)).of_le (by simp)

/-- The one-block weight map is uniformly Lipschitz on a compact set with
positive determinant and energy margins. -/
theorem exists_real_lipschitz_bound_threeStepWeightMap_regularCompact
    (lam : ι → ℝ) {delta energy : ℝ}
    (hdelta : 0 < delta) (henergy : 0 < energy) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ threeStepWeightRegularCompact lam delta energy,
        ∀ v ∈ threeStepWeightRegularCompact lam delta energy,
          dist (threeStepWeightMap lam w)
              (threeStepWeightMap lam v) ≤ L * dist w v := by
  apply compact_exists_real_lipschitz_bound_of_contDiffAt
    (isCompact_threeStepWeightRegularCompact lam hdelta)
  intro w hw
  exact (contDiffAt_threeStepWeightMap lam
    (threeStepWeightRegularCompact_det_ne hdelta hw)
    (threeStepWeightRegularCompact_energy_ne henergy hw)).of_le (by simp)

/-- The ambient normalized face retraction has the same limiting monic
cubic coefficients as the true even squared weights. -/
theorem ThreeStepCompletionData.faceRetraction_coefficients_tendsto_even
    {lam : ι → ℝ}
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) :
    Tendsto
      (fun n ↦ generalMonicCoefficients 3 lam
        (faceRetraction data.completion
          (spectralWeight (y (2 * n)))))
      atTop (nhds data.cEven) := by
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let R : ℕ → ι → ℝ := fun n ↦ faceRetraction data.completion (W n)
  have hprob : ∀ n, W n ∈ stdSimplex ℝ ι := by
    intro n
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  have hout : Tendsto
      (fun n ↦ weightOutsideMass data.completion (W n))
      atTop (nhds 0) := by
    simpa [W] using data.even_outside_summable.tendsto_atTop_zero
  have hhalf : ∀ᶠ n in atTop,
      weightOutsideMass data.completion (W n) ≤ 1 / 2 :=
    (hout.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ h ↦ h.le
  have hscaled : Tendsto
      (fun n ↦ 2 * weightOutsideMass data.completion (W n))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hout : Tendsto
      (fun n ↦ 2 * weightOutsideMass data.completion (W n))
      atTop (nhds (2 * 0)))
  have hdist : Tendsto (fun n ↦ dist (W n) (R n)) atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      hscaled
    filter_upwards [hhalf] with n hn
    rw [dist_comm]
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob n).1 (hprob n).2 (by
        simpa [weightOutsideMass] using hn)
  obtain ⟨delta₀, energy₀, hdelta₀, henergy₀, hstrong⟩ :=
    threeStepOrbit_even_weights_eventually_transitionCompact hblock
  let delta := delta₀ / 2
  let energy := energy₀ / 2
  have hdelta : 0 < delta := div_pos hdelta₀ (by norm_num)
  have henergy : 0 < energy := div_pos henergy₀ (by norm_num)
  have hstrong' : ∀ᶠ n in atTop,
      W n ∈ threeStepWeightTransitionCompact lam
        (2 * delta) (2 * energy) := by
    have hdeltaEq : 2 * delta = delta₀ := by
      dsimp [delta]
      ring
    have henergyEq : 2 * energy = energy₀ := by
      dsimp [energy]
      ring
    simpa [W, hdeltaEq, henergyEq] using hstrong
  obtain ⟨N, _returnL, _hreturnL, htail⟩ :=
    exists_threeStep_retraction_regular_lipschitz_tail
      hdelta henergy hprob hstrong' hout
  have hregular : ∀ᶠ n in atTop,
      W n ∈ threeStepWeightRegularCompact lam delta energy ∧
        R n ∈ threeStepWeightRegularCompact lam delta energy := by
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨(htail k).2.1.1, (htail k).2.2.1.1⟩
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_generalMonicCoefficients_three_regularCompact
      lam hdelta (energy := energy)
  have hscaledDist : Tendsto (fun n ↦ L * dist (W n) (R n))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hdist : Tendsto
      (fun n ↦ L * dist (W n) (R n)) atTop (nhds (L * 0)))
  have hcoeffDist : Tendsto
      (fun n ↦ dist
        (generalMonicCoefficients 3 lam (W n))
        (generalMonicCoefficients 3 lam (R n)))
      atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      hscaledDist
    filter_upwards [hregular] with n hn
    exact hLip (W n) hn.1 (R n) hn.2
  have hactual : Tendsto
      (fun n ↦ generalMonicCoefficients 3 lam (W n))
      atTop (nhds data.cEven) := by
    simpa [W, threeStepCoefficients] using data.even_coefficients
  simpa [R, W] using hactual.congr_dist hcoeffDist

/-- Ordered coordinates preserve the preceding ambient coefficient limit
exactly. -/
theorem ThreeStepCompletionData.ordered_retraction_coefficients_tendsto_even
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) :
    Tendsto
      (fun n ↦ generalMonicCoefficients 3
        (orderedCompletionSpectrum hlam data hcard)
        (orderedCompletionRetraction hlam data hcard n))
      atTop (nhds data.cEven) := by
  have hambient := data.faceRetraction_coefficients_tendsto_even hblock
  have hfun :
      (fun n ↦ generalMonicCoefficients 3
        (orderedCompletionSpectrum hlam data hcard)
        (orderedCompletionRetraction hlam data hcard n)) =
      (fun n ↦ generalMonicCoefficients 3 lam
        (faceRetraction data.completion
          (spectralWeight (y (2 * n))))) := by
    funext n
    rw [generalMonicCoefficients_orderedCompletionExtension
      hlam data hcard]
    rw [orderedCompletionExtension_orderedCompletionRetraction]
  rw [hfun]
  exact hambient

/-- The one-block images of the ambient completion-face retractions inherit
the true odd cubic-coefficient limit. -/
theorem ThreeStepCompletionData.faceRetraction_map_coefficients_tendsto_odd
    {lam : ι → ℝ}
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y) :
    Tendsto
      (fun n ↦ generalMonicCoefficients 3 lam
        (threeStepWeightMap lam
          (faceRetraction data.completion
            (spectralWeight (y (2 * n))))))
      atTop (nhds data.cOdd) := by
  let W : ℕ → ι → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let R : ℕ → ι → ℝ := fun n ↦ faceRetraction data.completion (W n)
  have hprob : ∀ n, W n ∈ stdSimplex ℝ ι := by
    intro n
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  have hout : Tendsto
      (fun n ↦ weightOutsideMass data.completion (W n))
      atTop (nhds 0) := by
    simpa [W] using data.even_outside_summable.tendsto_atTop_zero
  have hhalf : ∀ᶠ n in atTop,
      weightOutsideMass data.completion (W n) ≤ 1 / 2 :=
    (hout.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ h ↦ h.le
  have hscaled : Tendsto
      (fun n ↦ 2 * weightOutsideMass data.completion (W n))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hout : Tendsto
      (fun n ↦ 2 * weightOutsideMass data.completion (W n))
      atTop (nhds (2 * 0)))
  have hdist : Tendsto (fun n ↦ dist (W n) (R n)) atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      hscaled
    filter_upwards [hhalf] with n hn
    rw [dist_comm]
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob n).1 (hprob n).2 (by
        simpa [weightOutsideMass] using hn)
  obtain ⟨delta₀, energy₀, hdelta₀, henergy₀, hstrong⟩ :=
    threeStepOrbit_even_weights_eventually_transitionCompact hblock
  let delta := delta₀ / 2
  let energy := energy₀ / 2
  have hdelta : 0 < delta := div_pos hdelta₀ (by norm_num)
  have henergy : 0 < energy := div_pos henergy₀ (by norm_num)
  have hstrong' : ∀ᶠ n in atTop,
      W n ∈ threeStepWeightTransitionCompact lam
        (2 * delta) (2 * energy) := by
    have hdeltaEq : 2 * delta = delta₀ := by
      dsimp [delta]
      ring
    have henergyEq : 2 * energy = energy₀ := by
      dsimp [energy]
      ring
    simpa [W, hdeltaEq, henergyEq] using hstrong
  obtain ⟨N, _returnL, _hreturnL, htail⟩ :=
    exists_threeStep_retraction_regular_lipschitz_tail
      hdelta henergy hprob hstrong' hout
  have htransition : ∀ᶠ n in atTop,
      W n ∈ threeStepWeightTransitionCompact lam delta energy ∧
        R n ∈ threeStepWeightTransitionCompact lam delta energy := by
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨(htail k).2.1, (htail k).2.2.1⟩
  obtain ⟨Lmap, hLmap, hmapLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightMap_regularCompact
      lam hdelta henergy
  have hmapScaled : Tendsto
      (fun n ↦ Lmap * dist (W n) (R n)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hdist : Tendsto
      (fun n ↦ Lmap * dist (W n) (R n)) atTop (nhds (Lmap * 0)))
  have hmapDist : Tendsto
      (fun n ↦ dist (threeStepWeightMap lam (W n))
        (threeStepWeightMap lam (R n))) atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      hmapScaled
    filter_upwards [htransition] with n hn
    exact hmapLip (W n) hn.1.1 (R n) hn.2.1
  obtain ⟨Lcoeff, hLcoeff, hcoeffLip⟩ :=
    exists_real_lipschitz_bound_generalMonicCoefficients_three_regularCompact
      lam hdelta (energy := energy)
  have hcoeffScaled : Tendsto
      (fun n ↦ Lcoeff * dist (threeStepWeightMap lam (W n))
        (threeStepWeightMap lam (R n))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hmapDist : Tendsto
      (fun n ↦ Lcoeff * dist (threeStepWeightMap lam (W n))
        (threeStepWeightMap lam (R n))) atTop (nhds (Lcoeff * 0)))
  have hcoeffDist : Tendsto
      (fun n ↦ dist
        (generalMonicCoefficients 3 lam (threeStepWeightMap lam (W n)))
        (generalMonicCoefficients 3 lam (threeStepWeightMap lam (R n))))
      atTop (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      hcoeffScaled
    filter_upwards [htransition] with n hn
    exact hcoeffLip _ hn.1.2 _ hn.2.2
  have hmapW (n : ℕ) :
      threeStepWeightMap lam (W n) = spectralWeight (y (2 * n + 1)) := by
    simpa [W] using
      (spectralWeight_eq_threeStepWeightMap (hblock (2 * n))).symm
  have hactual : Tendsto
      (fun n ↦ generalMonicCoefficients 3 lam
        (threeStepWeightMap lam (W n))) atTop (nhds data.cOdd) := by
    have hfun :
        (fun n ↦ generalMonicCoefficients 3 lam
          (threeStepWeightMap lam (W n))) =
        (fun n ↦ threeStepCoefficients lam (y (2 * n + 1))) := by
      funext n
      rw [hmapW n]
      rfl
    rw [hfun]
    exact data.odd_coefficients
  simpa [R, W] using hactual.congr_dist hcoeffDist

/-- Ordered one-block images preserve the odd coefficient limit exactly. -/
theorem ThreeStepCompletionData.ordered_retraction_map_coefficients_tendsto_odd
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) :
    Tendsto
      (fun n ↦ generalMonicCoefficients 3
        (orderedCompletionSpectrum hlam data hcard)
        (threeStepWeightMap
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n)))
      atTop (nhds data.cOdd) := by
  have hambient := data.faceRetraction_map_coefficients_tendsto_odd hblock
  have hfun :
      (fun n ↦ generalMonicCoefficients 3
        (orderedCompletionSpectrum hlam data hcard)
        (threeStepWeightMap
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n))) =
      (fun n ↦ generalMonicCoefficients 3 lam
        (threeStepWeightMap lam
          (faceRetraction data.completion
            (spectralWeight (y (2 * n)))))) := by
    funext n
    rw [generalMonicCoefficients_orderedCompletionExtension
      hlam data hcard]
    rw [orderedCompletionExtension_threeStepWeightMap]
    rw [orderedCompletionExtension_orderedCompletionRetraction]
  rw [hfun]
  exact hambient

/-- The odd limiting cubic also has no zero at an ordered completion node. -/
theorem ThreeStepCompletionData.ordered_odd_eval_ne_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) (i : Fin m) :
    threeStepLimitEval data.cOdd
      (orderedCompletionSpectrum hlam data hcard i) ≠ 0 := by
  intro hz
  have hprod := data.ordered_completion_equation hlam hcard i
  rw [hz, mul_zero] at hprod
  exact data.energy_pos.ne' hprod.symm

/-- Eventually both the current ordered completion weight and its exact
one-block image have nonvanishing canonical cubic evaluations at every
completion node. -/
theorem ThreeStepCompletionData.eventually_ordered_retraction_current_map_eval_ne_zero
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) :
    ∀ᶠ n in atTop,
      (∀ i : Fin m,
        threeStepWeightEval
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard n)
          (orderedCompletionSpectrum hlam data hcard i) ≠ 0) ∧
      (∀ i : Fin m,
        threeStepWeightEval
          (orderedCompletionSpectrum hlam data hcard)
          (threeStepWeightMap
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard n))
          (orderedCompletionSpectrum hlam data hcard i) ≠ 0) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin m → ℝ :=
    orderedCompletionRetraction hlam data hcard
  have hEven := data.ordered_retraction_coefficients_tendsto_even
    hlam hblock hcard
  have hOdd := data.ordered_retraction_map_coefficients_tendsto_odd
    hlam hblock hcard
  have hcurrent : ∀ᶠ n in atTop, ∀ i : Fin m,
      threeStepWeightEval mu (w n) (mu i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hi := tendsto_threeStepLimitEval_of_coefficients hEven (mu i)
    exact hi.eventually
      (eventually_ne_nhds (data.ordered_even_eval_ne_zero hlam hcard i))
  have hmapped : ∀ᶠ n in atTop, ∀ i : Fin m,
      threeStepWeightEval mu (threeStepWeightMap mu (w n)) (mu i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hi := tendsto_threeStepLimitEval_of_coefficients hOdd (mu i)
    exact hi.eventually
      (eventually_ne_nhds (data.ordered_odd_eval_ne_zero hlam hcard i))
  filter_upwards [hcurrent, hmapped] with n hn hnmap
  simpa [mu, w, threeStepWeightEval] using And.intro hn hnmap

end

end ProofProject
