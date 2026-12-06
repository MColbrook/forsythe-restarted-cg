module

public import ProofProject.SixNodeTwoFaceCubicGcdColonActual
public import ProofProject.SixNodeCompletionSelfDualFixedForward

@[expose] public section


/-!
# Assembly after concrete two-face colon cancellation

The analytic four-line regular-sequence argument discharges both colon fields unconditionally on the nonnegative self-dual cubic-gcd
stratum. This leaves only the four coefficient-square memberships and the
two returned-normal face memberships in the local constructor.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 9000000

namespace SixNodeCubicGcdSplitRootData

/-- Concrete local assembly with the two colon hypotheses
removed. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_fourCoefficientSquares_and_faces_actual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (horder : lam gamma < lam beta)
    (hU : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hord.injective hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hord.injective hdet henergy hdetNext) ^ 2)
    (hKcleared : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hord.injective hdet henergy hdetNext henergyNext hfixed j +
          sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
            (pivot := pivot) hord.injective hdet henergy hdetNext j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hord.injective hdet henergy hdetNext) ^ 2)
    (hlowerFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointLowerRawReturnedNormal
        lam base gamma beta pivot)
      (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hupperFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointUpperRawReturnedNormal
        lam base gamma beta pivot)
      (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  obtain ⟨hlowerColon, hupperColon⟩ :=
    d.analyticPairColonCancellationAt_rawCurrentNormals_actual
      hord hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet
        henergy hdetNext henergyNext hfixed hself hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  exact
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_fourCoefficientSquares_and_faceColon
      hord.injective hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder hU hKcleared hlowerFace hlowerColon
          hupperFace hupperColon

end SixNodeCubicGcdSplitRootData

end

end ProofProject
