module

public import ProofProject.SixNodeOneFaceQuadraticGcdAnalyticChartUpgrade
public import ProofProject.SixNodeOneFaceQuadraticGcdSplitDistinct
public import ProofProject.SixNodeOneFaceRankTwoRegularSquare

@[expose] public section


/-!
# Actual analytic normal geometry on every non-self-dual positive edge

Coprime and linear-GCD factors give a retained rank-two chart.  A proper
quadratic GCD gives both analytic horizontal normal-crossing charts.  The
factor classification eliminates any unproved choice of local geometry.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

set_option maxHeartbeats 12000000

theorem sixNodeOneFaceCoefficient_normalGeometry_of_nonSelfDual
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho sigma : ℝ}
    (hord : SixNodeStrictOrder lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base = (X - C rho) * (X - C sigma))
    (hrho : rho ∈ Icc (lam 1) (lam 2)) (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hself : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    Nonempty (SixNodeOneFaceMovingNormalPairSubmersionData lam base alpha pivot) ∨
      ((∃ d : HorizontalNormalCrossingChartData (P := ℝ)
          (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
          (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
          (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) 0,
          AnalyticAt ℝ d.chart 0) ∧
        (∃ d : HorizontalNormalCrossingChartData (P := ℝ)
          (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
          (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
          (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) 0,
          AnalyticAt ℝ d.chart 0)) := by
  have hrs : rho < sigma := hrho.2.trans_lt (hord.2.2.1.trans_le hsigma.1)
  have hfromRank : Function.Surjective
      (sixNodeOneFaceFactorNormalCoefficientTangentMap lam base alpha) →
      Nonempty (SixNodeOneFaceMovingNormalPairSubmersionData lam base alpha pivot) := by
    intro hsurj
    exact nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_surjective
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hfixed hK hrs (sixNodeOneFaceFactorNormalEvaluationTangentMap_surjective hrs.ne hsurj)
  rcases monicCubic_coprime_or_linearGcd_or_quadraticGcd
      (sixNodeCanonicalCubic_isMonicOfDegree lam base)
      (sixNodeCanonicalCubic_isMonicOfDegree lam (threeStepWeightMap lam base)) hself with
    hcoprime | hlinear | hquadratic
  · exact Or.inl (hfromRank
      (sixNodeOneFaceFactorNormalCoefficientTangentMap_surjective_of_coprime
        hord.injective hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed hcoprime))
  · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hlinear
    exact Or.inl (hfromRank
      (sixNodeOneFaceFactorNormalCoefficientTangentMap_surjective_of_linearGcd
        hord.injective hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
          hG hA hB hPA hQB hAB))
  · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hquadratic
    obtain ⟨r0, r1, a, b, split, hr01, hr0a, hr1a, hPzero, hQzero⟩ :=
      exists_sixNodeQuadraticGcdSplitRootData_of_oneFaceQuadraticGcd_distinct
        hord hbaseAlpha hbaseRetained hdet henergy hfixed hG hA hB hPA hQB hAB
    have hnonneg : ∀ i, 0 ≤ base i := by
      intro i
      by_cases hi : i = alpha
      · rw [hi, hbaseAlpha]
      · exact (hbaseRetained i hi).le
    obtain ⟨⟨dl, hdl⟩, ⟨du, hdu⟩⟩ :=
      split.exists_oneFaceQuadraticGcd_horizontalNormalCrossingCharts_with_charts
        hr01 hr0a hr1a hord hnonneg hbaseAlpha hap hsum hdet henergy hdetNext
          henergyNext hfixed hPzero hQzero hK hrho hsigma hG hA hB hPA hQB hAB
    have hpre := split.oneFaceHorizontalPreChart_analyticAt
      hord.injective hap hbaseAlpha hsum hdet henergy hfixed hr01 hr0a hr1a
    obtain ⟨hl, hu⟩ := analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hK hrs
    refine Or.inr ⟨⟨dl, ?_⟩, ⟨du, ?_⟩⟩
    · rw [hdl]
      exact primaryStraightenedChart_analyticAt hpre hl
    · rw [hdu]
      exact primaryStraightenedChart_analyticAt hpre hu

end

end ProofProject
