module

public import ProofProject.SixNodePositiveLocalUniformActualPrimary
public import ProofProject.SixNodePositiveRootIncrementRankTwoColon
public import ProofProject.SixNodePositiveQuadraticGcdNormalCrossingChartLaw
public import ProofProject.SixNodePositiveSelfDualActualPrimaryColon

@[expose] public section


/-!
# Locally uniform actual-primary charts on the positive six-node stratum

The three algebraic possibilities for the pair of limiting monic cubics are
handled by the same probability-chart adapter. This module gives the
rank-two, quadratic-GCD, and self-dual local colon constructions in the
neighbourhood-uniform form needed by compact patching.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 24000000

namespace SixNodePseudoOrbitFactorSequenceData

private theorem positive_regularized_continuity
    {lam base : Fin 6 → ℝ} {rho₀ sigma₀ : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho₀) * (X - C sigma₀))
    (hrho₀ : rho₀ ∈ Ioo (lam 1) (lam 2))
    (hsigma₀ : sigma₀ ∈ Ioo (lam 3) (lam 4)) :
    (∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        ContinuousAt
          (sixNodePositiveTangentLowerRootRegularizedPrincipal lam base) p) ∧
      ∀ᶠ p in nhds (0 : SixNodeProbabilityTangent),
        ContinuousAt
          (sixNodePositiveTangentUpperRootRegularizedPrincipal lam base) p := by
  have horder : rho₀ < sigma₀ :=
    hrho₀.2.trans (hord.2.2.1.trans hsigma₀.1)
  have hdet : (finiteMomentGram 3 lam base).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hbasePos
  have henergyPos : 0 < threeStepWeightEnergy lam base :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hbasePos
  have hnextPos : ∀ i, 0 < threeStepWeightMap lam base i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hord.injective hbasePos hfixed
  have hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hnextPos
  have henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0 :=
    (sixNode_threeStepWeightEnergy_pos_of_positive
      hord.injective hnextPos).ne'
  have hlowerGap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0 :=
    (sixNodeLowerRootGapWeight_pos hrho₀).ne'
  have hupperGap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0 :=
    (sixNodeUpperRootGapWeight_pos hsigma₀).ne'
  obtain ⟨_hrho, _hsigma, _hlowerDelta, _hupperDelta, _hlowerQ,
      _hupperQ, hlowerSmooth, hupperSmooth⟩ :=
    contDiffAt_sixNodePositiveTangent_actualPrimaryRootData
      hord.injective hdet henergyPos.ne' hdetNext henergyNext hfixed hK
        horder hlowerGap hupperGap
  have hlowerOne : ContDiffAt ℝ 1
      (sixNodePositiveTangentLowerRootRegularizedPrincipal lam base) 0 :=
    hlowerSmooth.of_le (by simp)
  have hupperOne : ContDiffAt ℝ 1
      (sixNodePositiveTangentUpperRootRegularizedPrincipal lam base) 0 :=
    hupperSmooth.of_le (by simp)
  exact ⟨
    (hlowerOne.eventually (by simp)).mono fun _ hp ↦ hp.continuousAt,
    (hupperOne.eventually (by simp)).mono fun _ hp ↦ hp.continuousAt⟩

/-- A rank-two factorisation normal supplies one locally uniform positive
actual-primary chart. -/
theorem exists_positive_rankTwo_localUniform_actualPrimary_neighborhood
    {lam center : Fin 6 → ℝ} {rho₀ sigma₀ : ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    (hcenterPos : ∀ i, 0 < center i)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (hfixed : sixNodeCanonicalCubic lam center *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam center) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam center))
    (hK : sixNodeExplicitRecoveredQuadratic lam center =
      (X - C rho₀) * (X - C sigma₀))
    (hrho₀ : rho₀ ∈ Ioo (lam 1) (lam 2))
    (hsigma₀ : sigma₀ ∈ Ioo (lam 3) (lam 4))
    (hNrank : Module.finrank ℝ
      (LinearMap.range
        (sixNodeCubicFactorizationNormalMap
          (sixNodeCanonicalCubic lam center)
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam center)))) = 2) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ center ∈ U ∧
      ∃ crossBound : ℝ, 0 ≤ crossBound ∧
        ∀ (phi : ℕ → ℕ) (target : Fin 6 → ℝ),
          (∑ i : Fin 6, target i = 1) →
          (sixNodeCanonicalCubic lam target *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam target) =
            sixNodeNodalPolynomial lam +
              C (threeStepWeightEnergy lam target)) →
          (∀ n, ∑ i : Fin 6, w n i = 1) →
          Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
          target ∈ U →
          Nonempty (SixNodeActualPrimarySubsequenceWitnessData
            data phi crossBound) := by
  have hdet : (finiteMomentGram 3 lam center).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hcenterPos
  have henergyPos : 0 < threeStepWeightEnergy lam center :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hcenterPos
  have hnextPos : ∀ i, 0 < threeStepWeightMap lam center i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hord.injective hcenterPos hfixed
  have hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam center)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hnextPos
  have henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam center) ≠ 0 :=
    (sixNode_threeStepWeightEnergy_pos_of_positive
      hord.injective hnextPos).ne'
  have horder : rho₀ < sigma₀ :=
    hrho₀.2.trans (hord.2.2.1.trans hsigma₀.1)
  have hlowerGap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0 :=
    (sixNodeLowerRootGapWeight_pos hrho₀).ne'
  have hupperGap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0 :=
    (sixNodeUpperRootGapWeight_pos hsigma₀).ne'
  have hcoefficientSurj : Function.Surjective
      (sixNodePositiveFactorNormalCoefficientTangentMap lam center) :=
    sixNodePositiveFactorNormalCoefficientTangentMap_surjective_of_factorizationNormalRankTwo
      hord.injective hcenterPos hcenterSum hfixed hNrank
  have hevaluationSurj : Function.Surjective
      (sixNodePositiveFactorNormalEvaluationTangentMap
        lam center rho₀ sigma₀) :=
    sixNodePositiveFactorNormalEvaluationTangentMap_surjective
      horder.ne hcoefficientSurj
  obtain ⟨rankTwo⟩ :=
    nonempty_sixNodePositiveTangentMovingNormalPairSubmersionData_of_surjective
      hord.injective hcenterPos hcenterSum hfixed hK horder
        hevaluationSurj
  obtain ⟨lowerA, lowerB, hlowerAContinuous, hlowerBContinuous,
      _hlowerA₀, hlowerFixed, hlowerColon⟩ :=
    exists_sixNodePositiveTangentLowerRootGapNormalizedIncrement_colon_locallyContinuous_of_pairSubmersion
      hord.injective hcenterPos hcenterSum hdet henergyPos.ne' hdetNext
        henergyNext hfixed hK horder hlowerGap hupperGap rankTwo
  obtain ⟨upperA, upperB, hupperAContinuous, hupperBContinuous,
      _hupperA₀, hupperFixed, hupperColon⟩ :=
    exists_sixNodePositiveTangentUpperRootGapNormalizedIncrement_colon_locallyContinuous_of_pairSubmersion
      hord.injective hcenterPos hcenterSum hdet henergyPos.ne' hdetNext
        henergyNext hfixed hK horder hlowerGap hupperGap rankTwo
  obtain ⟨hlowerRegularized, hupperRegularized⟩ :=
    positive_regularized_continuity hord hcenterPos hcenterSum hfixed hK
      hrho₀ hsigma₀
  exact data.exists_positive_localUniform_actualPrimary_neighborhood
    hord hcenterPos hcenterSum lowerA lowerB upperA upperB
      hlowerAContinuous hlowerBContinuous hupperAContinuous hupperBContinuous
      hlowerRegularized hupperRegularized hlowerFixed hupperFixed
      hlowerColon hupperColon

/-- A proper quadratic common factor supplies one locally uniform positive
actual-primary chart. -/
theorem exists_positive_quadraticGcd_localUniform_actualPrimary_neighborhood
    {lam center : Fin 6 → ℝ} {rho₀ sigma₀ : ℝ}
    {G A B : Polynomial ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    (hcenterPos : ∀ i, 0 < center i)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (hfixed : sixNodeCanonicalCubic lam center *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam center) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam center))
    (hK : sixNodeExplicitRecoveredQuadratic lam center =
      (X - C rho₀) * (X - C sigma₀))
    (hrho₀ : rho₀ ∈ Ioo (lam 1) (lam 2))
    (hsigma₀ : sigma₀ ∈ Ioo (lam 3) (lam 4))
    (hG : G.IsMonicOfDegree 2)
    (hA : A.IsMonicOfDegree 1) (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam center = G * A)
    (hQB : sixNodeCanonicalCubic lam
      (threeStepWeightMap lam center) = G * B)
    (hcoprime : IsCoprime A B) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ center ∈ U ∧
      ∃ crossBound : ℝ, 0 ≤ crossBound ∧
        ∀ (phi : ℕ → ℕ) (target : Fin 6 → ℝ),
          (∑ i : Fin 6, target i = 1) →
          (sixNodeCanonicalCubic lam target *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam target) =
            sixNodeNodalPolynomial lam +
              C (threeStepWeightEnergy lam target)) →
          (∀ n, ∑ i : Fin 6, w n i = 1) →
          Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
          target ∈ U →
          Nonempty (SixNodeActualPrimarySubsequenceWitnessData
            data phi crossBound) := by
  have hdet : (finiteMomentGram 3 lam center).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hcenterPos
  have henergyPos : 0 < threeStepWeightEnergy lam center :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hcenterPos
  have hnextPos : ∀ i, 0 < threeStepWeightMap lam center i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hord.injective hcenterPos hfixed
  have hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam center)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hnextPos
  have henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam center) ≠ 0 :=
    (sixNode_threeStepWeightEnergy_pos_of_positive
      hord.injective hnextPos).ne'
  have horder : rho₀ < sigma₀ :=
    hrho₀.2.trans (hord.2.2.1.trans hsigma₀.1)
  have hlowerGap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0 :=
    (sixNodeLowerRootGapWeight_pos hrho₀).ne'
  have hupperGap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0 :=
    (sixNodeUpperRootGapWeight_pos hsigma₀).ne'
  obtain ⟨_lowerHorizontal, _upperHorizontal,
      ⟨lowerChart⟩, ⟨upperChart⟩⟩ :=
    proved_sixNodePositiveQuadraticGcdNormalCrossingChartLaw
      hord hcenterPos hcenterSum hfixed hK hrho₀ hsigma₀
        hG hA hB hPA hQB hcoprime
  obtain ⟨lowerA, lowerB, hlowerAContinuous, hlowerBContinuous,
      _hlowerA₀, hlowerFixed, hlowerColon⟩ :=
    exists_sixNodePositiveTangentLowerRootGapNormalizedIncrement_colon_locallyContinuous_of_normalCrossingChart
      (Pₗ := ℝ) hord.injective hcenterPos hcenterSum hdet henergyPos.ne'
        hdetNext henergyNext hfixed hK horder hlowerGap hupperGap lowerChart
  obtain ⟨upperA, upperB, hupperAContinuous, hupperBContinuous,
      _hupperA₀, hupperFixed, hupperColon⟩ :=
    exists_sixNodePositiveTangentUpperRootGapNormalizedIncrement_colon_locallyContinuous_of_normalCrossingChart
      (Pᵤ := ℝ) hord.injective hcenterPos hcenterSum hdet henergyPos.ne'
        hdetNext henergyNext hfixed hK horder hlowerGap hupperGap upperChart
  obtain ⟨hlowerRegularized, hupperRegularized⟩ :=
    positive_regularized_continuity hord hcenterPos hcenterSum hfixed hK
      hrho₀ hsigma₀
  exact data.exists_positive_localUniform_actualPrimary_neighborhood
    hord hcenterPos hcenterSum lowerA lowerB upperA upperB
      hlowerAContinuous hlowerBContinuous hupperAContinuous hupperBContinuous
      hlowerRegularized hupperRegularized hlowerFixed hupperFixed
      hlowerColon hupperColon

/-- The cubic-GCD self-dual calculation supplies one locally uniform
positive actual-primary chart. -/
theorem exists_positive_selfDual_localUniform_actualPrimary_neighborhood
    {lam center : Fin 6 → ℝ} {rho₀ sigma₀ r₀ r₁ r₂ : ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (split : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam center)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam)
    (hcenterPos : ∀ i, 0 < center i)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (hfixed : sixNodeCanonicalCubic lam center *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam center) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam center))
    (hself : sixNodeCanonicalCubic lam
        (threeStepWeightMap lam center) = sixNodeCanonicalCubic lam center)
    (hK : sixNodeExplicitRecoveredQuadratic lam center =
      (X - C rho₀) * (X - C sigma₀))
    (hrho₀ : rho₀ ∈ Ioo (lam 1) (lam 2))
    (hsigma₀ : sigma₀ ∈ Ioo (lam 3) (lam 4))
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : split.positiveCubic 0 = sixNodeCanonicalCubic lam center) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ center ∈ U ∧
      ∃ crossBound : ℝ, 0 ≤ crossBound ∧
        ∀ (phi : ℕ → ℕ) (target : Fin 6 → ℝ),
          (∑ i : Fin 6, target i = 1) →
          (sixNodeCanonicalCubic lam target *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam target) =
            sixNodeNodalPolynomial lam +
              C (threeStepWeightEnergy lam target)) →
          (∀ n, ∑ i : Fin 6, w n i = 1) →
          Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
          target ∈ U →
          Nonempty (SixNodeActualPrimarySubsequenceWitnessData
            data phi crossBound) := by
  have hdet : (finiteMomentGram 3 lam center).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hcenterPos
  have henergyPos : 0 < threeStepWeightEnergy lam center :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hcenterPos
  have hnextPos : ∀ i, 0 < threeStepWeightMap lam center i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hord.injective hcenterPos hfixed
  have hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam center)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hnextPos
  have henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam center) ≠ 0 :=
    (sixNode_threeStepWeightEnergy_pos_of_positive
      hord.injective hnextPos).ne'
  have horder : rho₀ < sigma₀ :=
    hrho₀.2.trans (hord.2.2.1.trans hsigma₀.1)
  have hlowerGap : sixNodeLowerRootGapWeight lam rho₀ ≠ 0 :=
    (sixNodeLowerRootGapWeight_pos hrho₀).ne'
  have hupperGap : sixNodeUpperRootGapWeight lam sigma₀ ≠ 0 :=
    (sixNodeUpperRootGapWeight_pos hsigma₀).ne'
  obtain ⟨lowerA, lowerB, upperA, upperB,
      hlowerAContinuous, hlowerBContinuous,
      hupperAContinuous, hupperBContinuous,
      _hlowerA₀, _hupperA₀, hlowerFixed, hupperFixed,
      hlowerColon, hupperColon⟩ :=
    split.exists_positiveActualPrimaryLocalColons_of_selfDualCubicGcd_actual
      hord hcenterPos hcenterSum hfixed hself hdet henergyPos.ne'
        hdetNext henergyNext hK horder hlowerGap hupperGap
          hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  obtain ⟨hlowerRegularized, hupperRegularized⟩ :=
    positive_regularized_continuity hord hcenterPos hcenterSum hfixed hK
      hrho₀ hsigma₀
  exact data.exists_positive_localUniform_actualPrimary_neighborhood
    hord hcenterPos hcenterSum lowerA lowerB upperA upperB
      hlowerAContinuous hlowerBContinuous hupperAContinuous hupperBContinuous
      hlowerRegularized hupperRegularized hlowerFixed hupperFixed
      hlowerColon hupperColon

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
