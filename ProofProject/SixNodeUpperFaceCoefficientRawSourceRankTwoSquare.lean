module

public import ProofProject.SixNodeUpperFaceCoefficientRawSourceFixedUnionChart
public import ProofProject.SixNodeUpperFaceCoefficientCubicRankTwoSquare
public import ProofProject.SixNodeTwoFaceIdealMembershipAllGcdAnalyticCoefficientSquares

@[expose] public section


/-!
# Rank-two fixed-union square for the upper source

On a factorisation-normal rank-two stratum, the retained endpoint-normal
evaluation is onto. The resulting physical four-normal chart, the all-GCD
coefficient squares, and the three automatic face jets together put
the actual upper source in the square of the fixed-union ideal.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

/-- Surjectivity of the retained normal evaluation supplies the physical
four-normal chart needed by the automatic fixed-union source theorem. -/
theorem
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_fixedUnion_of_normalEvaluationSurjective
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (horder : lam gamma < lam beta)
    (hsurj : Function.Surjective
      (sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta)) :
    AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot) 0 := by
  let E := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let q : E → ℝ :=
    sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot
  let p : E → ℝ := fun x ↦ x.1.2
  let a : E → ℝ :=
    sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot
  let yy : E → ℝ := fun x ↦ x.2
  have hqa := analyticAt_sixNodeUpperFaceCoefficientPhysicalNormals
    (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta horder
  have hq : AnalyticAt ℝ q 0 := by simpa only [q] using hqa.1
  have hp : AnalyticAt ℝ p 0 := by
    dsimp only [p]
    exact analyticAt_snd.comp analyticAt_fst
  have ha : AnalyticAt ℝ a 0 := by simpa only [a] using hqa.2
  have hyy : AnalyticAt ℝ yy 0 := by
    dsimp only [yy]
    exact analyticAt_snd
  have hnorm₀ := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hord.injective hdet henergy hfixed hgb hbaseGamma hbaseBeta
  have hq₀ : q 0 = 0 := by
    change -sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot
          (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) /
        (sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot 0 -
          sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot 0) = 0
    rw [hnorm₀.2.2.1]
    simp
  have hp₀ : p 0 = 0 := by rfl
  have ha₀ : a 0 = 0 := by
    simp only [a, sixNodeUpperFaceCoefficientPhysicalA,
      sixNodeUpperFaceCoefficientLowerRawPoint]
    rw [hnorm₀.1]
    simp
  have hyy₀ : yy 0 = 0 := by rfl
  have hfour : Function.Surjective
      (analyticFourNormalDerivative q p a yy 0) := by
    simpa only [q, p, a, yy] using
      (surjective_analyticFourNormalDerivative_sixNodeUpperFaceCoefficient_of_normalEvaluation
        (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
          hfixed hgb hbaseGamma hbaseBeta horder hsurj)
  obtain ⟨phi, psi, hphi, hphi0, hpsi, hpsi0, hright,
      hqcoord, hpcoord, hacoord, hycoord⟩ :=
    exists_analyticFourNormalChart hq hp ha hyy hq₀ hp₀ ha₀ hyy₀ hfour
  obtain ⟨hU, hKcleared⟩ :=
    sixNode_twoFaceIdealMembershipRawAnalyticCoefficientSquares_actual
      hord hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum hdet
        henergy hdetNext henergyNext hfixed
  exact
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientFixedUnion_of_lowerClearedIdealMembership_chart
      hord.injective hsum hdet henergy hdetNext henergyNext hfixed hgb hgp hbp
        hbaseGamma hbaseBeta hbaseRetained horder hU hKcleared
          hphi hphi0 hpsi hpsi0 hright
          (by simpa only [p] using hpcoord)
          (by simpa only [yy] using hycoord)
          (by simpa only [a] using hacoord)
          (by simpa only [q] using hqcoord)

/-- Algebraic rank two of the factorisation normal closes the actual upper
fixed-union square. -/
theorem
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_fixedUnion_of_factorizationNormalRankTwo
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (horder : lam gamma < lam beta)
    (hNrank : Module.finrank ℝ
      (LinearMap.range
        (sixNodeCubicFactorizationNormalMap
          (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam base)))) = 2) :
    AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot) 0 := by
  have hcoeff : Function.Surjective
      (sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta) :=
    sixNodeBoundaryRetainedNormalCoefficientMap_surjective_of_factorizationNormalRankTwo
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hNrank
  have heval : Function.Surjective
      (sixNodeBoundaryRetainedNormalEvaluationMap
        lam base gamma beta) :=
    sixNodeBoundaryRetainedNormalEvaluationMap_surjective
      hord.injective hgb hcoeff
  exact
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_fixedUnion_of_normalEvaluationSurjective
      hord hsum hdet henergy hdetNext henergyNext hfixed hgb hgp hbp
        hbaseGamma hbaseBeta hbaseRetained horder heval

end

end ProofProject
