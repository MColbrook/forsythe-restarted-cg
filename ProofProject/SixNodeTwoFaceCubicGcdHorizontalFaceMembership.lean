module

public import ProofProject.AnalyticMonicQuadraticDivisionLaw
public import ProofProject.SixNodeCompletionTwoFaceSelfDualTwoFaceReturnFinFourAdapter

@[expose] public section


/-!
# Closed cubic-gcd horizontal-face memberships

The analytic monic-quadratic division theorem closes the last conditional
boundary in the two-face cubic-gcd argument. This file exports both the
pair of raw face memberships and the completion core
provider without an analytic-law hypothesis.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 2000000

/-- Monic division on the singular horizontal face. -/
theorem proved_analyticFourLineHorizontalReducedFaceDivisionLaw :
    AnalyticFourLineHorizontalReducedFaceDivisionLaw :=
  analyticFourLineHorizontalReducedFaceDivisionLaw_of_monicQuadratic
    proved_analyticFourLineMonicQuadraticDivisionLawFor_real

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

/-- The lower and reflected upper raw face memberships, with no
remaining analytic division assumption. -/
theorem proved_analyticPairIdealMembershipAt_rawReturnedNormals
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
    (horder : lam gamma < lam beta) :
    AnalyticPairIdealMembershipAt
        (sixNodeSignedEndpointLowerRawReturnedNormal
          lam base gamma beta pivot)
        (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot) 0 ∧
      AnalyticPairIdealMembershipAt
        (sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot)
        (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot) 0 :=
  d.analyticPairIdealMembershipAt_rawReturnedNormals_of_fourLineReducedFaceDivision
    proved_analyticFourLineHorizontalReducedFaceDivisionLaw hord hgb hgp hbp
      hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy hdetNext
        henergyNext hfixed hself hr₀r₁ hr₀r₂ hr₁r₂ hPzero horder

end SixNodeCubicGcdSplitRootData

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- Closed completion self-dual two-face core provider. -/
theorem proved_sixNodeCompletionTwoFaceSelfDualTwoFaceReturnCoreProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    SixNodeCompletionTwoFaceSelfDualTwoFaceReturnCoreProvider
      hlam completion hcard :=
  sixNodeCompletionTwoFaceSelfDualTwoFaceReturnCoreProvider_of_finFourVariableQuadraticDivision
    hlam completion hcard proved_analyticFinFourVariableQuadraticDivisionLaw

end

end ProofProject
