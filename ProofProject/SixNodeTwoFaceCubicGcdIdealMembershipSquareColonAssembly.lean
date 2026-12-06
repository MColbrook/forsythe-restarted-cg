module

public import ProofProject.SixNodeTwoFaceCubicGcdRawAnalyticCoefficientSquares
public import ProofProject.SixNodeTwoFaceCubicGcdIdealMembershipColonAssembly

@[expose] public section


/-!
# Two-face assembly after analytic square promotion

This module combines the analytic promotion of all four
coefficient germs with the already-closed two-face colon calculation. The
only remaining local inputs are the two horizontal-face memberships.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 9000000

namespace SixNodeCubicGcdSplitRootData

/-- The actual four analytic coefficient squares and actual colon
cancellation reduce the local two-face core to its two horizontal-face
memberships. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_faces_actual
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
  obtain ⟨hU, hKcleared⟩ :=
    d.twoFaceIdealMembershipRawAnalyticCoefficientSquares_actual
      hord hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet
        henergy hdetNext henergyNext hfixed hself hr₀r₁ hr₀r₂ hr₁r₂ hPzero
          horder
  exact
    d.nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_fourCoefficientSquares_and_faces_actual
      hord hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet
        henergy hdetNext henergyNext hfixed hself hr₀r₁ hr₀r₂ hr₁r₂ hPzero
          horder hU hKcleared hlowerFace hupperFace

end SixNodeCubicGcdSplitRootData

end

end ProofProject
