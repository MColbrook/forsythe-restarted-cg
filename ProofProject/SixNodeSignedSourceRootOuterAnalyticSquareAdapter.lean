module

public import ProofProject.SixNodeSignedSourceIntrinsicSquareJetAdapter
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnConstructor

@[expose] public section


/-!
# Analytic-square input for the root outer quotients

The root-increment argument in starts from the analytic-germ
identity

`q - z * L ∈ (z,s)^2`.

`SixNodeSignedSourceIntrinsicSquareJetAdapter` consumes the corresponding
three-coefficient representative. This file is the direct, bridge between those two equivalent interfaces. In particular, it keeps
the root-increment square separate from the returned-normal pair core.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

/-- Analytic square-germ membership of `q - z * L` gives exactly the
coefficient form consumed by the intrinsic root-outer adapter. -/
theorem exists_intrinsicSquareJet_of_analyticPairSquareMembership
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q z s L : E → ℝ} {x : E}
    (hmem : AnalyticPairSquareMembershipAt
      (fun p ↦ q p - z p * L p) z s x) :
    ∃ a cross b : E → ℝ,
      AnalyticAt ℝ a x ∧ AnalyticAt ℝ cross x ∧
        AnalyticAt ℝ b x ∧
        ∀ᶠ p in nhds x,
          q p = z p * L p + z p ^ 2 * a p +
            z p * s p * cross p + s p ^ 2 * b p := by
  obtain ⟨a, cross, b, ha, hcross, hb, hdecomp⟩ :=
    hmem.toAnalyticData
  refine ⟨a, cross, b, ha, hcross, hb, ?_⟩
  filter_upwards [hdecomp] with p hp
  linarith

/-- Lower root-increment colon form from the analytic-germ
square identity. -/
theorem
    exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_normalForm_of_analyticSquareMembership
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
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
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    {L d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : AnalyticAt ℝ L 0)
    (hsquare : AnalyticPairSquareMembershipAt
      (fun p ↦
        sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
              lam base gamma beta pivot p -
          sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * L p)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0)
    (hquotientFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hcolonCancel : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hu : ContinuousAt u 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧
      A 0 = L 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerRootIncrement
            lam base gamma beta pivot
              (sixNodeSignedEndpointLowerRawColonPack p) =
          p.1.2 ^ 2 *
            (sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p * A p +
              d p *
                sixNodeSignedEndpointLowerRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  have hjet :=
    exists_intrinsicSquareJet_of_analyticPairSquareMembership hsquare
  exact
    exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_normalForm_of_intrinsicSquareJet
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hgp hbaseGamma hbaseBeta horder hL hjet hquotientFace
        hcolonCancel hu hrecovery

/-- Reflected upper root-increment colon form from the analytic-germ square identity. -/
theorem
    exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_normalForm_of_analyticSquareMembership
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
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
    (hgb : gamma ≠ beta) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    {L d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : AnalyticAt ℝ L 0)
    (hsquare : AnalyticPairSquareMembershipAt
      (fun p ↦
        sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
              lam base gamma beta pivot p -
          sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p * L p)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0)
    (hquotientFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hcolonCancel : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hu : ContinuousAt u 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧
      A 0 = L 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperRootIncrement
            lam base gamma beta pivot
              (sixNodeSignedEndpointUpperRawColonPack p) =
          p.1.2 ^ 2 *
            (sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p * A p +
              d p *
                sixNodeSignedEndpointUpperRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  have hjet :=
    exists_intrinsicSquareJet_of_analyticPairSquareMembership hsquare
  exact
    exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_normalForm_of_intrinsicSquareJet
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbp hbaseGamma hbaseBeta horder hL hjet hquotientFace
        hcolonCancel hu hrecovery

end

end ProofProject
