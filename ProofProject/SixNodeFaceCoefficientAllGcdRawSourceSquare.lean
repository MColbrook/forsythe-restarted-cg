module

public import ProofProject.SixNodeTwoFaceIdealMembershipAllGcdAnalyticCoefficientSquares
public import ProofProject.SixNodeUpperFaceCoefficientSelectedSourceBridge

@[expose] public section


/-!
# Exact moving-normal source squares on every GCD stratum

This module connects the all-strata coefficient package to the
upper and lower exact-return sources. The result is
the moving-normal square. The later fixed-union incidence argument is a
separate strengthening.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 12000000

/-- At every regular two-face fixed-sheet state, both exact normalized
sources lie in the square of their moving-normal ideals,
without a coprimality assumption on the consecutive cubics. -/
theorem sixNode_twoFaceFaceCoefficientRawSourceSquares_actual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    AnalyticPairSquareMembershipAt
        (sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot)
        (fun x ↦ sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot (sixNodeUpperFaceCoefficientUpperRawPoint x))
        (fun x ↦ sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot (sixNodeUpperFaceCoefficientUpperRawPoint x)) 0 ∧
      AnalyticPairSquareMembershipAt
        (sixNodeLowerFaceCoefficientRawSourceDifference
          lam base gamma beta pivot)
        (fun x ↦ sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot (sixNodeLowerFaceCoefficientLowerRawPoint x))
        (fun x ↦ sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot (sixNodeLowerFaceCoefficientLowerRawPoint x)) 0 := by
  obtain ⟨hU, hKcleared⟩ :=
    sixNode_twoFaceIdealMembershipRawAnalyticCoefficientSquares_actual
      hord hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext hfixed
  have hpair :=
    analyticPairSquareMembershipAt_sixNodeSignedEndpointRaw_exactReturnNormalized_pair_of_lowerClearedIdealMembership
      hord.injective hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder hU hKcleared
  exact ⟨hpair.2.toUpperFaceCoefficientConcreteChart,
    hpair.1.toLowerFaceCoefficientConcreteChart⟩

end

end ProofProject
