module

public import ProofProject.SixNodePositiveQuadraticGcdSplit
public import ProofProject.SixNodePositiveQuadraticGcdCurvatureTransport
public import ProofProject.SixNodePositiveNormalCrossingRegularSquare
public import ProofProject.SixNodePositiveTangentFixedForwardSampling

@[expose] public section


/-!
# Fixed-forward sampling from positive quadratic-gcd charts

This module isolates the final argument from the geometric chart
construction. Once lower- and upper-primary normal-crossing charts are
available, the generic square division, punctured curvature transport, and
fixed-multiplier sampler give the required subsequence-local conclusion.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 6000000

variable {Pₗ Pᵤ : Type}
  [NormedAddCommGroup Pₗ] [NormedSpace ℝ Pₗ] [FiniteDimensional ℝ Pₗ]
  [NormedAddCommGroup Pᵤ] [NormedSpace ℝ Pᵤ] [FiniteDimensional ℝ Pᵤ]

namespace SixNodeClusterSubsequenceFixedForwardData

/-- Positive quadratic-gcd fixed-forward control, conditional only on the
two local normal-crossing charts. -/
theorem nonempty_of_positiveQuadraticGcd_of_normalCrossingCharts
    {lam base : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rhoSeq sigmaSeq rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rhoSeq sigmaSeq rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    {G A B : Polynomial ℝ}
    (hG : G.IsMonicOfDegree 2)
    (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {lowerHorizontal upperHorizontal : SixNodeProbabilityTangent → ℝ}
    (lowerChart : HorizontalNormalCrossingChartData
      (P := Pₗ)
      (sixNodePositiveTangentCurrentLowerNormal lam base)
      (sixNodePositiveTangentCurrentUpperNormal lam base)
      lowerHorizontal 0)
    (upperChart : HorizontalNormalCrossingChartData
      (P := Pᵤ)
      (sixNodePositiveTangentCurrentUpperNormal lam base)
      (sixNodePositiveTangentCurrentLowerNormal lam base)
      upperHorizontal 0)
    {m : ℝ} (hm : m < 1) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m) := by
  obtain ⟨r₀, r₁, a, b, split, hPzero, hQzero⟩ :=
    exists_sixNodeQuadraticGcdSplitRootData_of_positiveQuadraticGcd
      hord hbase hfixed hG hA hB hPA hQB hcoprime
  have hrs : rho < sigma :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  obtain ⟨square⟩ :=
    nonempty_sixNodePositiveTangentReturnedNormalPairSquareData_of_normalCrossingCharts
      hord.injective hbase hsum hfixed hK hrs lowerChart upperChart
  obtain ⟨hlowerResidual, hupperResidual⟩ :=
    split.pairSquare_residuals_pos_of_positiveFixedFactorAllocation
      square hord hbase hsum hfixed hK hrho hsigma hPzero hQzero
  obtain ⟨hlower, hupper⟩ :=
    square.eventually_fixedMultiplier hord.injective hbase hfixed hK hrs
      hlowerResidual hupperResidual hm
  exact nonempty_of_positiveTangentFixedForwardGerms
    hord data hwSum hsum hlower hupper

end SixNodeClusterSubsequenceFixedForwardData

end

end ProofProject
