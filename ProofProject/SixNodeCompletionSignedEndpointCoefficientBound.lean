module

public import ProofProject.SixNodeCompletionCompactMovingTwoFaceFamily
public import ProofProject.SixNodeCompletionUniformTailShift

@[expose] public section


/-!
# Bounded primary coefficients along four signed endpoint germs

Only continuity at the four masked germ centres is needed to bound the two
sampled primary coefficients on a tail.  This is weaker than a
global compact-family construction and is the coefficient bound consumed by
the neutral-free geometric argument.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators

/-- Two functions sampled among the four signed endpoint charts are jointly
bounded after a finite shift, provided every masked chart subsequence tends
to its corresponding germ centre. -/
theorem exists_shift_common_abs_bound_two_pointwiseSignedEndpointGerms
    {X : Type*} [TopologicalSpace X]
    (chart : ℕ → SixNodeSignedEndpointChartIndex)
    (point : ℕ → X)
    (center : SixNodeSignedEndpointChartIndex → X)
    (hpoint : ∀ j, Tendsto
      (fun n ↦ if chart n = j then point n else center j)
      atTop (nhds (center j)))
    (f g : SixNodeSignedEndpointChartIndex → X → ℝ)
    (hf : ∀ j, ContinuousAt (f j) (center j))
    (hg : ∀ j, ContinuousAt (g j) (center j)) :
    ∃ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      |f (chart (N + n)) (point (N + n))| ≤ B ∧
      |g (chart (N + n)) (point (N + n))| ≤ B := by
  let localBound : SixNodeSignedEndpointChartIndex → ℝ := fun j ↦
    |f j (center j)| + |g j (center j)| + 2
  let B : ℝ := ∑ j, localBound j
  have hlocalNonneg : ∀ j, 0 ≤ localBound j := by
    intro j
    dsimp only [localBound]
    positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hlocalNonneg j
  have hlocal_le (j : SixNodeSignedEndpointChartIndex) :
      localBound j ≤ B :=
    Finset.single_le_sum (fun k _ ↦ hlocalNonneg k)
      (Finset.mem_univ j)
  have hfLocal (j : SixNodeSignedEndpointChartIndex) :
      ∀ᶠ x in nhds (center j), |f j x| ≤ B := by
    have hclose : ∀ᶠ x in nhds (center j),
        |f j x - f j (center j)| < 1 := by
      have hball := (hf j).tendsto.eventually
        (Metric.ball_mem_nhds (f j (center j)) (by norm_num : (0 : ℝ) < 1))
      simpa only [Metric.mem_ball, Real.dist_eq] using hball
    filter_upwards [hclose] with x hx
    have htriangle :
        |f j x| ≤ |f j x - f j (center j)| + |f j (center j)| := by
      calc
        |f j x| = |(f j x - f j (center j)) + f j (center j)| := by
          ring_nf
        _ ≤ _ := abs_add_le _ _
    have hj := hlocal_le j
    dsimp only [localBound] at hj
    linarith [abs_nonneg (g j (center j))]
  have hgLocal (j : SixNodeSignedEndpointChartIndex) :
      ∀ᶠ x in nhds (center j), |g j x| ≤ B := by
    have hclose : ∀ᶠ x in nhds (center j),
        |g j x - g j (center j)| < 1 := by
      have hball := (hg j).tendsto.eventually
        (Metric.ball_mem_nhds (g j (center j)) (by norm_num : (0 : ℝ) < 1))
      simpa only [Metric.mem_ball, Real.dist_eq] using hball
    filter_upwards [hclose] with x hx
    have htriangle :
        |g j x| ≤ |g j x - g j (center j)| + |g j (center j)| := by
      calc
        |g j x| = |(g j x - g j (center j)) + g j (center j)| := by
          ring_nf
        _ ≤ _ := abs_add_le _ _
    have hj := hlocal_le j
    dsimp only [localBound] at hj
    linarith [abs_nonneg (f j (center j))]
  have hfTail : ∀ᶠ n in atTop,
      |f (chart n) (point n)| ≤ B :=
    eventually_pointwiseSignedEndpointGerm_property_of_masked_tendsto
      chart point center hpoint (fun j x ↦ |f j x| ≤ B) hfLocal
  have hgTail : ∀ᶠ n in atTop,
      |g (chart n) (point n)| ≤ B :=
    eventually_pointwiseSignedEndpointGerm_property_of_masked_tendsto
      chart point center hpoint (fun j x ↦ |g j x| ≤ B) hgLocal
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hfTail.and hgTail)
  refine ⟨N, B, hB, fun n ↦ ?_⟩
  exact hN (N + n) (Nat.le_add_right N n)

namespace SixNodePseudoOrbitFactorSequenceData

/-- A common absolute bound for the two primary coefficients gives the
gap-weighted coefficient bound required by the geometric convergence
consumer.  The fixed spectral interval widths are the only additional
constants. -/
theorem UniformCurrentReturnRootNormalForm.exists_gapWeightedCoefficient_bound_of_abs_bound
    {lam : Fin 6 → ℝ} {hord : SixNodeStrictOrder lam}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn}
    (uniform : UniformCurrentReturnRootNormalForm hord data)
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hRho : ∀ n, |uniform.normalForm.coefficientRho n| ≤ B₀)
    (hSigma : ∀ n, |uniform.normalForm.coefficientSigma n| ≤ B₀) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ n,
        |sixNodeLowerRootGapWeight lam (rho n) *
          uniform.normalForm.coefficientRho n| ≤ B) ∧
      ∀ n,
        |sixNodeUpperRootGapWeight lam (sigma n) *
          uniform.normalForm.coefficientSigma n| ≤ B := by
  let lowerWidthBound := (lam 2 - lam 1) ^ 2 * B₀
  let upperWidthBound := (lam 4 - lam 3) ^ 2 * B₀
  let B := max lowerWidthBound upperWidthBound
  have hlowerNonneg : 0 ≤ lowerWidthBound :=
    mul_nonneg (sq_nonneg _) hB₀
  have hupperNonneg : 0 ≤ upperWidthBound :=
    mul_nonneg (sq_nonneg _) hB₀
  have hB : 0 ≤ B := hlowerNonneg.trans (le_max_left _ _)
  refine ⟨B, hB, ?_, ?_⟩
  · intro n
    have hrho := (data.root0 n).2.1
    have hgapNonneg : 0 ≤ sixNodeLowerRootGapWeight lam (rho n) :=
      (sixNodeLowerRootGapWeight_pos hrho).le
    have hgap : sixNodeLowerRootGapWeight lam (rho n) ≤
        (lam 2 - lam 1) ^ 2 := by
      unfold sixNodeLowerRootGapWeight
      have hleft : rho n - lam 1 ≤ lam 2 - lam 1 :=
        sub_le_sub_right hrho.2.le (lam 1)
      have hright : lam 2 - rho n ≤ lam 2 - lam 1 :=
        sub_le_sub_left hrho.1.le (lam 2)
      simpa [pow_two] using mul_le_mul hleft hright
        (sub_nonneg.mpr hrho.2.le) (sub_nonneg.mpr hord.2.1.le)
    rw [abs_mul, abs_of_nonneg hgapNonneg]
    exact (mul_le_mul hgap (hRho n) (abs_nonneg _) (sq_nonneg _)).trans
      (le_max_left _ _)
  · intro n
    have hsigma := (data.root0 n).2.2
    have hgapNonneg : 0 ≤ sixNodeUpperRootGapWeight lam (sigma n) :=
      (sixNodeUpperRootGapWeight_pos hsigma).le
    have hgap : sixNodeUpperRootGapWeight lam (sigma n) ≤
        (lam 4 - lam 3) ^ 2 := by
      unfold sixNodeUpperRootGapWeight
      have hleft : sigma n - lam 3 ≤ lam 4 - lam 3 :=
        sub_le_sub_right hsigma.2.le (lam 3)
      have hright : lam 4 - sigma n ≤ lam 4 - lam 3 :=
        sub_le_sub_left hsigma.1.le (lam 4)
      simpa [pow_two] using mul_le_mul hleft hright
        (sub_nonneg.mpr hsigma.2.le)
        (sub_nonneg.mpr hord.2.2.2.1.le)
    rw [abs_mul, abs_of_nonneg hgapNonneg]
    exact (mul_le_mul hgap (hSigma n) (abs_nonneg _) (sq_nonneg _)).trans
      (le_max_right _ _)

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
