module

public import ProofProject.FiveNodeUniformCurvature
public import ProofProject.FiveNodeRegularCoordinateLipschitz
public import ProofProject.ThreeStepCompletionExactReturnLimits

@[expose] public section


/-!
# Asymptotic scalar data for the five-node completion return

The completion coefficient limits imply that the reciprocal normal tends to
zero while all five recovered ratios stay uniformly nonzero.  This yields
arbitrarily small relative pivot displacement.  A uniform curvature bound
then shows that the exact return normalization tends to one.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The fixed `1/32` completion estimate upgrades to arbitrary positive
accuracy; this is the exact asymptotic hypothesis used by the scalar normal
multiplier. -/
theorem ThreeStepCompletionData.eventually_ordered_retraction_relativePivotDisplacement_le
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard
    ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ i : Fin 5,
      |fiveNodePivotDisplacement mu (w n) /
        (mu i - fiveNodePivot mu (w n))| ≤ eps := by
  dsimp only
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let A : ℕ → ℝ := fun n ↦
    fiveNodeMomentNormal mu (w n) (fiveNodePivot mu (w n))
  have hw (n : ℕ) (i : Fin 5) : 0 ≤ w n i :=
    (data.ordered_retraction_pos_of_spectralWeight_ne_zero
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
    simpa using hA.abs
  intro eps heps
  have hthreshold : 0 < eps * s0 := mul_pos heps hs0
  have hsmallA : ∀ᶠ n in atTop, |A n| ≤ eps * s0 :=
    (habsA.eventually (eventually_lt_nhds hthreshold)).mono
      fun _ hn ↦ hn.le
  filter_upwards [hratio, hsmallA] with n hnRatio hnSmall
  intro i
  have hbound := fiveNode_abs_pivotDisplacement_div_gap_le
    (lam := mu) (w := w n) (s0 := s0) (hw n) hs0 i (hnRatio i)
  calc
    |fiveNodePivotDisplacement mu (w n) /
        (mu i - fiveNodePivot mu (w n))| ≤ |A n| / s0 := by
      simpa [A] using hbound
    _ ≤ eps := by
      apply (div_le_iff₀ hs0).2
      simpa [mul_comm] using hnSmall

/-- The exact five-node return normalization tends to one along the ordered
completion pseudo-orbit. -/
theorem ThreeStepCompletionData.ordered_retraction_returnNormalization_tendsto_one
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    Tendsto
      (fun n ↦ fiveNodeReturnNormalization
        (orderedCompletionSpectrum hlam data hcard)
        (orderedCompletionRetraction hlam data hcard n))
      atTop (nhds 1) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let A : ℕ → ℝ := fun n ↦
    fiveNodeMomentNormal mu (w n) (fiveNodePivot mu (w n))
  let B : ℕ → ℝ := fun n ↦
    fiveNodeMomentCurvature mu (w n) (fiveNodePivot mu (w n))
  let R := fiveNodeUniformGapRadius mu
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hwpos (n : ℕ) (i : Fin 5) : 0 < w n i :=
    data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard n i
  have hsum (n : ℕ) : ∑ i : Fin 5, w n i = 1 := by
    exact (orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by norm_num) n).2
  have hA : Tendsto A atTop (nhds 0) := by
    simpa [A, mu, w] using
      data.ordered_retraction_momentNormal_tendsto_zero
        hlam hblock hnonzero hcard
  have hR : 0 < R := fiveNodeUniformGapRadius_pos mu
  obtain ⟨s0, hs0, hratio⟩ :=
    data.ordered_retraction_eventually_ratio_lower_bound
      hlam hblock hnonzero hcard
  have hgap : ∀ᶠ n in atTop, ∀ i : Fin 5,
      mu i - fiveNodePivot mu (w n) ≠ 0 := by
    filter_upwards [hratio] with n hn
    intro i hzero
    have hi := hn i
    rw [hzero] at hi
    simp at hi
    linarith
  have hcurv : ∀ᶠ n in atTop, 1 / R ^ 2 ≤ B n := by
    filter_upwards [hgap] with n hn
    apply fiveNode_one_div_sq_le_momentCurvature
      (fun i ↦ (hwpos n i).le) (hsum n) hn hR
    intro i
    exact (fiveNode_abs_gap_lt_uniformGapRadius hmu (hwpos n) i).le
  have hBpos : ∀ᶠ n in atTop, 0 < B n := by
    filter_upwards [hcurv] with n hn
    exact (div_pos (by norm_num) (sq_pos_of_pos hR)).trans_le hn
  have hbound : ∀ᶠ n in atTop,
      A n ^ 2 / B n ≤ R ^ 2 * A n ^ 2 := by
    filter_upwards [hcurv, hBpos] with n hn hnPos
    have hinv : 1 / B n ≤ R ^ 2 := by
      apply (div_le_iff₀ hnPos).2
      have h := (div_le_iff₀ (sq_pos_of_pos hR)).1 hn
      nlinarith
    calc
      A n ^ 2 / B n = A n ^ 2 * (1 / B n) := by ring
      _ ≤ A n ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left hinv (sq_nonneg (A n))
      _ = R ^ 2 * A n ^ 2 := by ring
  have hupper : Tendsto (fun n ↦ R ^ 2 * A n ^ 2)
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul (hA.pow 2) : Tendsto
      (fun n ↦ R ^ 2 * A n ^ 2) atTop (nhds (R ^ 2 * 0 ^ 2)))
  have hratioZero : Tendsto (fun n ↦ A n ^ 2 / B n)
      atTop (nhds 0) := by
    apply squeeze_zero'
      (hBpos.mono fun n hn ↦ div_nonneg (sq_nonneg (A n)) hn.le)
      hbound hupper
  have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) :=
    tendsto_const_nhds
  simpa [fiveNodeReturnNormalization, A, B, mu, w] using
    hone.sub hratioZero

/-- The ordered retractions and their exact returns eventually lie in one
common evaluation-safe compact.  The evaluation margin is chosen only after
passing to the five nonzero limiting cubic evaluations. -/
theorem ThreeStepCompletionData.exists_eventually_ordered_retraction_and_return_coordinateSafeCompact
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let w := orderedCompletionRetraction hlam data hcard
    ∃ delta energy evalMargin : ℝ,
      0 < delta ∧ 0 < energy ∧ 0 < evalMargin ∧
        ∀ᶠ n in atTop,
          w n ∈ fiveNodeCoordinateSafeCompact
              mu delta energy evalMargin ∧
            threeStepWeightReturn mu (w n) ∈
              fiveNodeCoordinateSafeCompact
                mu delta energy evalMargin := by
  dsimp only
  let mu := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let L : Fin 5 → ℝ := fun i ↦
    threeStepLimitEval data.cEven (mu i)
  let values : Finset ℝ := Finset.univ.image fun i : Fin 5 ↦ |L i|
  have hvalues : values.Nonempty :=
    ⟨|L 0|, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  let m : ℝ := values.min' hvalues
  have hLpos (i : Fin 5) : 0 < |L i| := by
    exact abs_pos.mpr (data.ordered_even_eval_ne_zero hlam hcard i)
  have hmpos : 0 < m := by
    have hmmem : m ∈ values := Finset.min'_mem values hvalues
    rw [Finset.mem_image] at hmmem
    obtain ⟨i, -, hi⟩ := hmmem
    rw [← hi]
    exact hLpos i
  have hmle (i : Fin 5) : m ≤ |L i| :=
    Finset.min'_le values |L i|
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  obtain ⟨delta, energy, hdelta, henergy, hboth⟩ :=
    data.exists_eventually_ordered_retraction_and_return_transitionCompact
      hlam hblock hcard
  have hcurrentCoefficients :=
    data.ordered_retraction_coefficients_tendsto_even
      hlam hblock hcard
  have hreturnCoefficients :=
    data.ordered_retraction_return_coefficients_tendsto_even
      hlam hblock hcard
  have hcurrentMargin : ∀ᶠ n in atTop, ∀ i : Fin 5,
      m / 2 ≤ |threeStepWeightEval mu (w n) (mu i)| := by
    rw [Filter.eventually_all]
    intro i
    have heval := tendsto_threeStepLimitEval_of_coefficients
      hcurrentCoefficients (mu i)
    have habs := (continuous_abs.tendsto (L i)).comp (by
      simpa [mu, w, L, threeStepWeightEval] using heval)
    have hnear : ∀ᶠ x : ℝ in nhds |L i|, m / 2 < x :=
      eventually_gt_nhds (lt_of_lt_of_le (by linarith) (hmle i))
    exact (habs.eventually hnear).mono fun _ hn ↦ hn.le
  have hreturnMargin : ∀ᶠ n in atTop, ∀ i : Fin 5,
      m / 2 ≤
        |threeStepWeightEval mu
          (threeStepWeightReturn mu (w n)) (mu i)| := by
    rw [Filter.eventually_all]
    intro i
    have heval := tendsto_threeStepLimitEval_of_coefficients
      hreturnCoefficients (mu i)
    have habs := (continuous_abs.tendsto (L i)).comp (by
      simpa [mu, w, L, threeStepWeightEval] using heval)
    have hnear : ∀ᶠ x : ℝ in nhds |L i|, m / 2 < x :=
      eventually_gt_nhds (lt_of_lt_of_le (by linarith) (hmle i))
    exact (habs.eventually hnear).mono fun _ hn ↦ hn.le
  refine ⟨delta, energy, m / 2, hdelta, henergy, by linarith, ?_⟩
  filter_upwards [hboth, hcurrentMargin, hreturnMargin] with n hn hc hr
  exact ⟨⟨hn.1.1, hc⟩, ⟨hn.2.1, hr⟩⟩

end

end ProofProject
