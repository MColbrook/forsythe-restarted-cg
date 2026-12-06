module

public import ProofProject.SixNodeOrbitCombinedRootNormalForm

@[expose] public section


/-!
# The minimal divided root-increment input

The pointwise Taylor theorem gives an `O(‖z‖²)` remainder, but root increment estimates need the sharper boundary-compatible estimates

`|R_rho| ≤ B d_rho d_sigma z_sigma²`,
`|R_sigma| ≤ B d_sigma d_rho z_rho²`.

This module treats those two estimates as the hypothesis. On
the strict orbit tail both gap factors are positive, so the estimates force
the residual to vanish when the transverse normal vanishes. Division by
the nonzero scalar otherwise constructs the exact cross coefficients. Thus
the estimates imply the full exact combined normal form without assuming
the coefficient functions `B_rho`, `B_sigma` in advance.
-/

namespace ProofProject

noncomputable section

open Filter Set

namespace SixNodeOrbitMovingBaseChartData

/-- Smallest quantitative boundary-division statement sufficient to recover
the exact normal form on a strict shifted orbit tail.

The principal coefficients here are the actual off-fixed analytic
coefficients. Their strict sign persistence is recorded separately from the
two cross-gap remainder inequalities. -/
structure UniformDividedRootIncrementEstimates
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data) where
  coefficientRho : ℕ → ℝ
  coefficientSigma : ℕ → ℝ
  lowerRate : ℝ
  upperRate : ℝ
  crossBound : ℝ
  lowerRate_pos : 0 < lowerRate
  upperRate_pos : 0 < upperRate
  crossBound_nonneg : 0 ≤ crossBound
  coefficientRho_le : ∀ n, coefficientRho n ≤ -lowerRate
  coefficientSigma_ge : ∀ n, upperRate ≤ coefficientSigma n
  lower_remainder_bound : ∀ n,
    |data.lowerCombinedNormalContribution n -
        sixNodeLowerRootGapWeight lam (rho n) * coefficientRho n *
          data.lowerIncomingNormal n| ≤
      crossBound * sixNodeLowerRootGapWeight lam (rho n) *
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2
  upper_remainder_bound : ∀ n,
    |data.upperCombinedNormalContribution n -
        sixNodeUpperRootGapWeight lam (sigma n) * coefficientSigma n *
          data.upperIncomingNormal n| ≤
      crossBound * sixNodeUpperRootGapWeight lam (sigma n) *
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2

/-- The divided inequalities construct the exact analytic-coefficient
package.  At a zero transverse normal the relevant residual is forced to be
zero; otherwise the cross coefficient is the residual divided by the three
strictly positive scalar factors. -/
theorem nonempty_uniformCombinedRootNormalForm_of_dividedEstimates
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data)
    (estimates : UniformDividedRootIncrementEstimates hord data chart) :
    Nonempty (UniformCombinedRootNormalForm hord data chart) := by
  let residualRho : ℕ → ℝ := fun n ↦
    data.lowerCombinedNormalContribution n -
      sixNodeLowerRootGapWeight lam (rho n) *
        estimates.coefficientRho n * data.lowerIncomingNormal n
  let residualSigma : ℕ → ℝ := fun n ↦
    data.upperCombinedNormalContribution n -
      sixNodeUpperRootGapWeight lam (sigma n) *
        estimates.coefficientSigma n * data.upperIncomingNormal n
  let crossCoeffRho : ℕ → ℝ := fun n ↦
    if data.upperIncomingNormal n = 0 then 0
    else residualRho n /
      (sixNodeLowerRootGapWeight lam (rho n) *
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2)
  let crossCoeffSigma : ℕ → ℝ := fun n ↦
    if data.lowerIncomingNormal n = 0 then 0
    else residualSigma n /
      (sixNodeUpperRootGapWeight lam (sigma n) *
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2)
  have hcrossRho (n : ℕ) :
      |crossCoeffRho n| ≤ estimates.crossBound := by
    by_cases hz : data.upperIncomingNormal n = 0
    · simp [crossCoeffRho, hz, estimates.crossBound_nonneg]
    · have hdRho : 0 < sixNodeLowerRootGapWeight lam (rho n) :=
        sixNodeLowerRootGapWeight_pos (data.root0 n).2.1
      have hdSigma : 0 < sixNodeUpperRootGapWeight lam (sigma n) :=
        sixNodeUpperRootGapWeight_pos (data.root0 n).2.2
      have hzsq : 0 < data.upperIncomingNormal n ^ 2 :=
        sq_pos_of_ne_zero hz
      have hden : 0 <
          sixNodeLowerRootGapWeight lam (rho n) *
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 :=
        mul_pos (mul_pos hdRho hdSigma) hzsq
      simp only [crossCoeffRho, if_neg hz]
      rw [abs_div, abs_of_pos hden]
      apply (div_le_iff₀ hden).2
      simpa [residualRho, mul_assoc] using
        estimates.lower_remainder_bound n
  have hcrossSigma (n : ℕ) :
      |crossCoeffSigma n| ≤ estimates.crossBound := by
    by_cases hz : data.lowerIncomingNormal n = 0
    · simp [crossCoeffSigma, hz, estimates.crossBound_nonneg]
    · have hdRho : 0 < sixNodeLowerRootGapWeight lam (rho n) :=
        sixNodeLowerRootGapWeight_pos (data.root0 n).2.1
      have hdSigma : 0 < sixNodeUpperRootGapWeight lam (sigma n) :=
        sixNodeUpperRootGapWeight_pos (data.root0 n).2.2
      have hzsq : 0 < data.lowerIncomingNormal n ^ 2 :=
        sq_pos_of_ne_zero hz
      have hden : 0 <
          sixNodeUpperRootGapWeight lam (sigma n) *
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 :=
        mul_pos (mul_pos hdSigma hdRho) hzsq
      simp only [crossCoeffSigma, if_neg hz]
      rw [abs_div, abs_of_pos hden]
      apply (div_le_iff₀ hden).2
      simpa [residualSigma, mul_assoc] using
        estimates.upper_remainder_bound n
  have hlower (n : ℕ) : data.lowerCombinedNormalContribution n =
      sixNodeLowerRootGapWeight lam (rho n) *
          estimates.coefficientRho n * data.lowerIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * crossCoeffRho n := by
    by_cases hz : data.upperIncomingNormal n = 0
    · have hbound := estimates.lower_remainder_bound n
      have hzero : residualRho n = 0 := by
        have habs : |residualRho n| = 0 := by
          apply le_antisymm
          · simpa [residualRho, hz] using hbound
          · exact abs_nonneg _
        exact abs_eq_zero.mp habs
      simp only [crossCoeffRho, if_pos hz]
      simp only [mul_zero, pow_two, add_zero]
      exact sub_eq_zero.mp hzero
    · have hdRho : 0 < sixNodeLowerRootGapWeight lam (rho n) :=
        sixNodeLowerRootGapWeight_pos (data.root0 n).2.1
      have hdSigma : 0 < sixNodeUpperRootGapWeight lam (sigma n) :=
        sixNodeUpperRootGapWeight_pos (data.root0 n).2.2
      have hden :
          sixNodeLowerRootGapWeight lam (rho n) *
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hdRho.ne' hdSigma.ne')
          (pow_ne_zero 2 hz)
      have hdivide : residualRho n =
          (sixNodeLowerRootGapWeight lam (rho n) *
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2) *
            (residualRho n /
              (sixNodeLowerRootGapWeight lam (rho n) *
                sixNodeUpperRootGapWeight lam (sigma n) *
                  data.upperIncomingNormal n ^ 2)) := by
        field_simp
      simp only [crossCoeffRho, if_neg hz]
      dsimp [residualRho] at hdivide
      linarith
  have hupper (n : ℕ) : data.upperCombinedNormalContribution n =
      sixNodeUpperRootGapWeight lam (sigma n) *
          estimates.coefficientSigma n * data.upperIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * crossCoeffSigma n := by
    by_cases hz : data.lowerIncomingNormal n = 0
    · have hbound := estimates.upper_remainder_bound n
      have hzero : residualSigma n = 0 := by
        have habs : |residualSigma n| = 0 := by
          apply le_antisymm
          · simpa [residualSigma, hz] using hbound
          · exact abs_nonneg _
        exact abs_eq_zero.mp habs
      simp only [crossCoeffSigma, if_pos hz]
      simp only [mul_zero, pow_two, add_zero]
      exact sub_eq_zero.mp hzero
    · have hdRho : 0 < sixNodeLowerRootGapWeight lam (rho n) :=
        sixNodeLowerRootGapWeight_pos (data.root0 n).2.1
      have hdSigma : 0 < sixNodeUpperRootGapWeight lam (sigma n) :=
        sixNodeUpperRootGapWeight_pos (data.root0 n).2.2
      have hden :
          sixNodeUpperRootGapWeight lam (sigma n) *
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hdSigma.ne' hdRho.ne')
          (pow_ne_zero 2 hz)
      have hdivide : residualSigma n =
          (sixNodeUpperRootGapWeight lam (sigma n) *
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2) *
            (residualSigma n /
              (sixNodeUpperRootGapWeight lam (sigma n) *
                sixNodeLowerRootGapWeight lam (rho n) *
                  data.lowerIncomingNormal n ^ 2)) := by
        field_simp
      simp only [crossCoeffSigma, if_neg hz]
      dsimp [residualSigma] at hdivide
      linarith
  exact ⟨{
    coefficientRho := estimates.coefficientRho
    coefficientSigma := estimates.coefficientSigma
    crossCoeffRho := crossCoeffRho
    crossCoeffSigma := crossCoeffSigma
    lowerRate := estimates.lowerRate
    upperRate := estimates.upperRate
    bound := 2 * estimates.crossBound
    lowerRate_pos := estimates.lowerRate_pos
    upperRate_pos := estimates.upperRate_pos
    bound_nonneg := mul_nonneg (by norm_num) estimates.crossBound_nonneg
    coefficientRho_le := estimates.coefficientRho_le
    coefficientSigma_ge := estimates.coefficientSigma_ge
    crossCoeff_sum_bound := by
      intro n
      have hrho := hcrossRho n
      have hsigma := hcrossSigma n
      linarith
    lower_combined := hlower
    upper_combined := hupper }⟩

/-- All convergence consequences of the full combined normal form are
therefore available directly from the two divided remainder inequalities. -/
theorem roots_tendsto_of_uniformDividedEstimates_and_chordCoercive
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ} {shift : ℕ}
    {rho sigma : ℕ → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : SixNodeOrbitNormalSequenceData lam
      (fun k ↦ spectralWeight (y (2 * shift + k))) rho sigma)
    (chart : SixNodeOrbitMovingBaseChartData lam hord data)
    (estimates : UniformDividedRootIncrementEstimates hord data chart)
    {multiplierRho multiplierSigma forcingCoeffRho forcingCoeffSigma :
      ℕ → ℝ}
    {c : ℝ}
    (hc : 0 < c)
    (hMultiplierRho : ∀ n, 0 ≤ multiplierRho n)
    (hMultiplierSigma : ∀ n, 0 ≤ multiplierSigma n)
    (hForcingCoeffRho : ∀ n, 0 ≤ forcingCoeffRho n)
    (hForcingCoeffSigma : ∀ n, 0 ≤ forcingCoeffSigma n)
    (hrecRho : ∀ n, data.lowerIncomingNormal (n + 1) =
      multiplierRho n * data.lowerIncomingNormal n +
        sixNodeUpperRootGapWeight lam (sigma n) *
          data.upperIncomingNormal n ^ 2 * forcingCoeffRho n)
    (hrecSigma : ∀ n, data.upperIncomingNormal (n + 1) =
      multiplierSigma n * data.upperIncomingNormal n +
        sixNodeLowerRootGapWeight lam (rho n) *
          data.lowerIncomingNormal n ^ 2 * forcingCoeffSigma n)
    (hcoercive : ∀ n,
      c * sixNodeWeightedRootNormalSq lam (rho n) (sigma n)
        (data.lowerIncomingNormal n) (data.upperIncomingNormal n) ≤
          threeStepSameParityChordSq
            (fun k ↦ y (2 * shift + k)) (2 * n)) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc (lam 1) (lam 2) ∧
      sigmaStar ∈ Icc (lam 3) (lam 4) ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
  let normalForm : UniformCombinedRootNormalForm hord data chart :=
    Classical.choice
      (nonempty_uniformCombinedRootNormalForm_of_dividedEstimates
        hord data chart estimates)
  exact roots_tendsto_of_uniformCombinedRootNormalForm_and_chordCoercive
    hord hblock data chart normalForm hc
      hMultiplierRho hMultiplierSigma
      hForcingCoeffRho hForcingCoeffSigma
      hrecRho hrecSigma hcoercive

end SixNodeOrbitMovingBaseChartData

end

end ProofProject
