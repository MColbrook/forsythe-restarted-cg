module

public import ProofProject.FiveNodeCompletionExternalMassModel
public import ProofProject.FiveNodeEndpointResponseLower

@[expose] public section


/-!
# Completion-level finite-external one-crossing adapter

The finite-coordinate one-crossing theorem applies to the tail of an ordered
five-node completion. The proof uses the two external-mass sums, stable-mode
absorption, positivity, evaluation and pivot-gap regularity, small intrinsic
displacement, and the exact positive scaling to the next retraction.

the hypotheses describe only one common analytic derivative tube.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the duplicated ambient chart, the selected external mass is exactly
the completion neutral mass. -/
theorem sum_fiveNodeCompletionExternalMass_selected_eq_neutralMass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (data : ThreeStepCompletionData lam y) (n : ℕ) :
    (∑ i, if i ∈ threeStepCompletionNeutralIndices data then
        fiveNodeCompletionExternalMass data
          (spectralWeight (y (2 * n))) i else 0) =
      threeStepCompletionNeutralMass data (y (2 * n)) := by
  classical
  unfold threeStepCompletionNeutralMass
  rw [← Finset.sum_filter]
  have hfilter :
      Finset.univ.filter (fun i ↦
        i ∈ threeStepCompletionNeutralIndices data) =
        threeStepCompletionNeutralIndices data := by
    ext i
    simp
  rw [hfilter]
  apply Finset.sum_congr rfl
  intro i hi
  have hneutral :=
    mem_threeStepCompletionNeutralIndices_iff data i |>.1 hi
  simp [hi, fiveNodeCompletionExternalMass,
    hneutral.not_mem_completion]

/-- The complementary duplicated external mass is exactly the completion
stable mass. -/
theorem sum_fiveNodeCompletionExternalMass_unselected_eq_stableMass
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y) (n : ℕ) :
    (∑ i, if i ∈ threeStepCompletionNeutralIndices data then 0 else
        fiveNodeCompletionExternalMass data
          (spectralWeight (y (2 * n))) i) =
      threeStepCompletionStableMass data (y (2 * n)) := by
  classical
  have hpoint (i : ι) :
      (if i ∈ threeStepCompletionNeutralIndices data then 0 else
          fiveNodeCompletionExternalMass data
            (spectralWeight (y (2 * n))) i) =
        if i ∈ threeStepCompletionStableIndices data then
          spectralWeight (y (2 * n)) i else 0 := by
    by_cases hs : i ∈ threeStepCompletionStableIndices data
    · have hstable :=
        mem_threeStepCompletionStableIndices_iff data i |>.1 hs
      have hn : i ∉ threeStepCompletionNeutralIndices data :=
        Finset.disjoint_left.mp
          (threeStepCompletionStableIndices_disjoint_neutralIndices data)
          hs
      simp [hs, hn, fiveNodeCompletionExternalMass,
        hstable.not_mem_completion]
    · by_cases hn : i ∈ threeStepCompletionNeutralIndices data
      · simp [hs, hn]
      · by_cases hc : i ∈ data.completion
        · simp [hs, hn, fiveNodeCompletionExternalMass, hc]
        · rcases data.external_stable_or_neutral hblock hnonzero hc with
            hsi | hni
          · exact False.elim (hs
              (mem_threeStepCompletionStableIndices_iff data i |>.2 hsi))
          · exact False.elim (hn
              (mem_threeStepCompletionNeutralIndices_iff data i |>.2 hni))
  rw [show (∑ i, if i ∈ threeStepCompletionNeutralIndices data then 0 else
      fiveNodeCompletionExternalMass data
        (spectralWeight (y (2 * n))) i) =
      ∑ i, if i ∈ threeStepCompletionStableIndices data then
        spectralWeight (y (2 * n)) i else 0 by
    apply Finset.sum_congr rfl
    intro i _
    exact hpoint i]
  unfold threeStepCompletionStableMass
  rw [← Finset.sum_filter]
  have hfilter :
      Finset.univ.filter (fun i ↦
        i ∈ threeStepCompletionStableIndices data) =
        threeStepCompletionStableIndices data := by
    ext i
    simp
  rw [hfilter]

/-- The intrinsic five-node displacement is uniformly as small as required
by the exact weak-sign transport on a late completion tail. -/
theorem ThreeStepCompletionData.eventually_ordered_retraction_pivotDisplacement_small
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard
    ∀ᶠ n in atTop, ∀ i : Fin 5,
      |fiveNodePivotDisplacement mu (w n) /
        (mu i - fiveNodePivot mu (w n))| ≤ 1 / 32 := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let A : ℕ → ℝ := fun n ↦
    fiveNodeMomentNormal mu (w n) (fiveNodePivot mu (w n))
  have hw (n : ℕ) (i : Fin 5) : 0 ≤ w n i := by
    exact (data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard n i).le
  obtain ⟨s0, hs0, hratio⟩ :=
    data.ordered_retraction_eventually_ratio_lower_bound
      hlam hblock hnonzero hcard
  have hA : Tendsto A atTop (nhds 0) := by
    simpa [A, mu, w] using
      data.ordered_retraction_momentNormal_tendsto_zero
        hlam hblock hnonzero hcard
  have habsA : Tendsto (fun n ↦ |A n|) atTop (nhds 0) := by
    change Tendsto (abs ∘ A) atTop (nhds 0)
    simpa using (continuous_abs.tendsto 0).comp hA
  have hsmallA : ∀ᶠ n in atTop, |A n| ≤ s0 / 32 := by
    have hpos : 0 < s0 / 32 := div_pos hs0 (by norm_num)
    exact (habsA.eventually (eventually_lt_nhds hpos)).mono
      fun _ hn ↦ hn.le
  filter_upwards [hratio, hsmallA] with n hnRatio hnSmall
  intro i
  have hbound := fiveNode_abs_pivotDisplacement_div_gap_le
    (lam := mu) (w := w n) (s0 := s0) (hw n) hs0 i (hnRatio i)
  calc
    |fiveNodePivotDisplacement mu (w n) /
        (mu i - fiveNodePivot mu (w n))| ≤ |A n| / s0 := by
      simpa [A] using hbound
    _ ≤ 1 / 32 := by
      apply (div_le_iff₀ hs0).2
      nlinarith

/-- Completion-level one-crossing theorem with every non-analytic orbit
premise discharged.  The sole remaining package is a common regular tube
with oriented selected/all-coordinate derivative bounds and eventual box
inclusion. -/
theorem fiveNodeCompletion_momentNormalEventuallyOriented_of_jointTube
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (orientation : ℝ)
    (horientation : orientation = 1 ∨ orientation = -1)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {K : Set (FiveNodeExternalReturnPoint ι)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeRegular : ∀ p ∈ Metric.cthickening delta K,
      FiveNodeExternalReturnedJointRegular
        (orderedCompletionSpectrum hlam data hcard) lam data.energy p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ threeStepCompletionNeutralIndices data,
        k0 ≤ orientation *
          (fderiv ℝ
            (fiveNodeExternalReturnedRescaledRegularNormalJoint
              (orderedCompletionSpectrum hlam data hcard)
              lam data.energy) p) (fiveNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : ι,
      -L ≤ orientation *
        (fderiv ℝ
          (fiveNodeExternalReturnedRescaledRegularNormalJoint
            (orderedCompletionSpectrum hlam data hcard)
            lam data.energy) p) (fiveNodeExternalJointDirection k))
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : ι → ℝ,
      (∀ k, Z k ∈ Icc 0
        (fiveNodeCompletionExternalMass data
          (spectralWeight (y (2 * n))) k)) →
      (orderedCompletionRetraction hlam data hcard n, Z) ∈
        Metric.cthickening delta K) :
    FiveNodeCompletionMomentNormalEventuallyOriented hlam data hcard := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let E : ℕ → ι → ℝ := fun n ↦
    fiveNodeCompletionExternalMass data (spectralWeight (y (2 * n)))
  have hE (n : ℕ) (i : ι) : 0 ≤ E n i := by
    dsimp [E, fiveNodeCompletionExternalMass]
    split <;> simp [spectralWeight, sq_nonneg]
  have hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ k, if k ∈ threeStepCompletionNeutralIndices data then 0 else E n k) ≤
        epsilon *
          (∑ k, if k ∈ threeStepCompletionNeutralIndices data then
            E n k else 0) := by
    intro epsilon hepsilon
    filter_upwards [data.stable_even_mass_isLittleO_neutral_even_mass
      hblock hnonzero hneutral epsilon hepsilon] with n hn
    simpa [E,
      sum_fiveNodeCompletionExternalMass_unselected_eq_stableMass
        hblock hnonzero data n,
      sum_fiveNodeCompletionExternalMass_selected_eq_neutralMass data n]
      using hn
  have hwpos : ∀ᶠ n in atTop, ∀ i, 0 < w n i :=
    Filter.Eventually.of_forall fun n i ↦ by
      exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
        hlam (fun k j ↦ by
          simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
        hcard n i
  have hsum : ∀ᶠ n in atTop, ∑ i : Fin 5, w n i = 1 :=
    Filter.Eventually.of_forall fun n ↦ by
      simpa [w] using
        (orderedCompletionRetraction_mem_stdSimplex_of_nonzero
          hlam hnonzero data hcard (by norm_num) n).2
  have heval : ∀ᶠ n in atTop, ∀ i,
      threeStepWeightEval mu (w n) (mu i) ≠ 0 := by
    simpa [mu, w] using
      (data.eventually_ordered_retraction_current_map_eval_ne_zero
        hlam hblock hcard).mono (fun _ hn ↦ hn.1)
  have hevalMap : ∀ᶠ n in atTop, ∀ i,
      threeStepWeightEval mu (threeStepWeightMap mu (w n))
        (mu i) ≠ 0 := by
    simpa [mu, w] using
      (data.eventually_ordered_retraction_current_map_eval_ne_zero
        hlam hblock hcard).mono (fun _ hn ↦ hn.2)
  have hevalReturn : ∀ᶠ n in atTop, ∀ i,
      threeStepWeightEval mu (threeStepWeightReturn mu (w n))
        (mu i) ≠ 0 := by
    simpa [mu, w] using
      data.eventually_ordered_retraction_return_eval_ne_zero
        hlam hblock hcard
  have hsmall : ∀ᶠ n in atTop, ∀ i,
      |fiveNodePivotDisplacement mu (w n) /
        (mu i - fiveNodePivot mu (w n))| ≤ 1 / 32 := by
    simpa [mu, w] using
      data.eventually_ordered_retraction_pivotDisplacement_small
        hlam hblock hnonzero hcard
  have hgap : ∀ᶠ n in atTop, ∀ i,
      mu i - fiveNodePivot mu (w n) ≠ 0 := by
    obtain ⟨s0, hs0, hratio⟩ :=
      data.ordered_retraction_eventually_ratio_lower_bound
        hlam hblock hnonzero hcard
    filter_upwards [hratio] with n hn
    intro i hzero
    have hri := hn i
    rw [hzero] at hri
    simp at hri
    linarith
  have hgapReturn : ∀ᶠ n in atTop, ∀ i,
      mu i - fiveNodePivot mu (threeStepWeightReturn mu (w n)) ≠ 0 := by
    filter_upwards [hwpos, heval, hevalMap, hevalReturn] with n
      hnPos hnEval hnEvalMap hnEvalReturn
    let wp := threeStepWeightReturn mu (w n)
    have hH : 0 < threeStepWeightEnergy mu (w n) :=
      fiveNode_threeStepWeightEnergy_pos_of_positive
        (orderedCompletionSpectrum_strictMono hlam data hcard).injective hnPos
    have huPos (i : Fin 5) :
        0 < threeStepWeightMap mu (w n) i :=
      threeStepWeightMap_pos (hnPos i) (hnEval i) hH
    have hJ : 0 < threeStepWeightEnergy mu
        (threeStepWeightMap mu (w n)) :=
      fiveNode_threeStepWeightEnergy_pos_of_positive
        (orderedCompletionSpectrum_strictMono hlam data hcard).injective huPos
    have hwpPos (i : Fin 5) : 0 < wp i := by
      unfold wp threeStepWeightReturn
      exact threeStepWeightMap_pos (huPos i)
        (by
          simpa only [threeStepWeightPolynomial_eval] using hnEvalMap i)
        hJ
    intro i hzero
    have hdet : (finiteMomentGram 3 mu wp).det ≠ 0 :=
      finiteMomentGram_three_det_ne_zero_of_positive_five
        (orderedCompletionSpectrum_strictMono hlam data hcard).injective hwpPos
    have horth := generalMonicCoefficients_orthogonal 3 mu wp hdet
    have henergy : 0 < generalMonicEnergy 3 mu wp
        (generalMonicCoefficients 3 mu wp) := by
      simpa [threeStepWeightEnergy, cubicMonicEnergy,
        generalMonicEnergy] using
        fiveNode_threeStepWeightEnergy_pos_of_positive
          (lam := mu) (w := wp)
          (orderedCompletionSpectrum_strictMono hlam data hcard).injective hwpPos
    have hrec :
        wp i * generalMonicEval 3 (generalMonicCoefficients 3 mu wp)
            (mu i) =
          generalMonicEnergy 3 mu wp (generalMonicCoefficients 3 mu wp) *
            fiveNodeNodalWeight mu i *
              (mu i - fiveNodePivot mu wp) := by
      exact fiveNode_cubic_recovery_pivot
        (orderedCompletionSpectrum_strictMono hlam data hcard).injective
        hwpPos horth henergy i
    have hzero' : mu i - fiveNodePivot mu wp = 0 := by
      simpa [wp] using hzero
    rw [hzero', mul_zero] at hrec
    exact (mul_ne_zero (hwpPos i).ne' (by
      simpa only [wp, threeStepWeightEval] using hnEvalReturn i)) hrec
  have hscale : ∀ᶠ n in atTop, ∃ c : ℝ, 0 < c ∧
      fiveNodeExternalReturnedCoreRescaled mu lam (w n) data.energy (E n) =
        fun i ↦ c * w (n + 1) i :=
    Filter.Eventually.of_forall fun n ↦ by
      simpa [mu, w, E] using
        fiveNodeCompletion_externalReturnedCoreRescaled_eq_pos_mul_next
          hlam hblock hnonzero data hcard n
  have hone := eventually_oneSided_fiveNodeMomentNormal_of_jointTube
    mu lam data.energy orientation (threeStepCompletionNeutralIndices data)
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
    horientation data.energy_pos.ne' hk0 hL
    (by simpa [mu] using htubeRegular)
    (by simpa [mu] using htubeSelected)
    (by simpa [mu] using htubeAll)
    w E hE
    (by simpa [w, E] using hboxTube)
    hlittle hwpos hsum heval hevalReturn hgap hgapReturn hsmall hscale
  simpa [FiveNodeCompletionMomentNormalEventuallyOriented, mu, w] using hone

end

end ProofProject
