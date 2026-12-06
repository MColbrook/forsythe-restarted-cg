module

public import ProofProject.SixNodeSignedSourceRootOuterLocalContinuity
public import ProofProject.SixNodeTwoFaceSelfDualActualPrimarySquare
public import ProofProject.SixNodeTwoFaceSelfDualActualPrimaryFaceMembership
public import ProofProject.SixNodeTwoFaceCubicGcdColonActual
public import ProofProject.SixNodeTwoFaceLocalUniformActualPrimary

@[expose] public section


/-!
# Self-dual cubic-gcd two-face local uniformity

The actual-primary square, rank-free horizontal-face cancellation, and
actual current-normal colon cancellation give locally continuous root colons on both reflected endpoint charts. The common two-face sampler
then promotes these pointwise analytic data to one ambient weight
neighbourhood and one subsequence-independent transverse bound.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 16000000

namespace SixNodePseudoOrbitFactorSequenceData

theorem exists_twoFaceSelfDualCubicGcd_localUniform_actualPrimary_neighborhood
    {lam center : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {r₀ r₁ r₂ : ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam center)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hcenterGamma : center gamma = 0)
    (hcenterBeta : center beta = 0)
    (hcenterRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < center i)
    (hcenterSum : ∑ i : Fin 6, center i = 1)
    (hdet : (finiteMomentGram 3 lam center).det ≠ 0)
    (henergy : threeStepWeightEnergy lam center ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam center)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam center) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam center *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam center) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam center))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam center) =
      sixNodeCanonicalCubic lam center)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam center) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ center ∈ U ∧
      ∃ crossBound : ℝ, 0 ≤ crossBound ∧
        ∀ (phi : ℕ → ℕ) (target : Fin 6 → ℝ),
          (∑ i : Fin 6, target i = 1) →
          (∀ i, 0 ≤ target i) →
          ((finiteMomentGram 3 lam target).det ≠ 0) →
          (threeStepWeightEnergy lam target ≠ 0) →
          ((finiteMomentGram 3 lam
              (threeStepWeightMap lam target)).det ≠ 0) →
          (threeStepWeightEnergy lam (threeStepWeightMap lam target) ≠ 0) →
          (sixNodeCanonicalCubic lam target *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam target) =
            sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam target)) →
          (∀ n, ∑ i : Fin 6, w n i = 1) →
          (∀ n i, 0 ≤ w n i) →
          Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
          target ∈ U →
          Nonempty (SixNodeActualPrimarySubsequenceWitnessData
            data phi crossBound) := by
  have hlowerSquare :=
    d.analyticPairSquareMembershipAt_lowerRawRegularizedRemainder_actual
      hord hgamma hbeta hgb hgp hbp horder hcenterGamma hcenterBeta
        hcenterRetained hcenterSum hdet henergy hdetNext henergyNext hfixed
          hself hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  have hupperSquare :=
    d.analyticPairSquareMembershipAt_upperRawRegularizedRemainder_actual
      hord hgamma hbeta hgb hgp hbp horder hcenterGamma hcenterBeta
        hcenterRetained hcenterSum hdet henergy hdetNext henergyNext hfixed
          hself hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  obtain ⟨hlowerFace, hupperFace⟩ :=
    d.analyticPairIdealMembershipAt_rawActualOuterQuotients
      hord hgb hgp hbp hcenterGamma hcenterBeta hcenterRetained hcenterSum
        hdet henergy hdetNext henergyNext hfixed hself hr₀r₁ hr₀r₂
          hr₁r₂ hPzero horder
  obtain ⟨hlowerCancel, hupperCancel⟩ :=
    d.analyticPairColonCancellationAt_rawCurrentNormals_actual
      hord hgb hgp hbp hcenterGamma hcenterBeta hcenterRetained hcenterSum
        hdet henergy hdetNext henergyNext hfixed hself hr₀r₁ hr₀r₂
          hr₁r₂ hPzero
  let Raw := (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let lowerL : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawRecoveredPrimary
      lam center gamma beta pivot
  let upperL : Raw → ℝ :=
    sixNodeSignedEndpointUpperRawRecoveredPrimary
      lam center gamma beta pivot
  let oppositeSquare : Raw → ℝ := fun p ↦ p.2 ^ 2
  let one : Raw → ℝ := fun _ ↦ 1
  have hlowerL : AnalyticAt ℝ lowerL 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hcenterGamma hcenterBeta
        hcenterRetained hdet henergy hfixed
  have hupperL : AnalyticAt ℝ upperL 0 :=
    analyticAt_sixNodeSignedEndpointUpperRawRecoveredPrimary
      (pivot := pivot) hord hgamma hbeta hgb horder hcenterGamma hcenterBeta
        hcenterRetained hdet henergy hfixed
  have hlowerLEven : (fun p : Raw ↦ lowerL (p.1, -p.2))
      =ᶠ[nhds 0] lowerL := by
    filter_upwards [] with p
    simp only [lowerL, sixNodeSignedEndpointLowerRawRecoveredPrimary,
      sixNodeSignedEndpointLowerRawRegularizedPrincipal,
      sixNodeSignedEndpointLowerRawRecoveryUnit,
      sixNodeSignedEndpointLowerRawColonPack,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
    rw [sixNodeSignedEndpointWeight_neg_upper]
  have hupperLEven : (fun p : Raw ↦ upperL (p.1, -p.2))
      =ᶠ[nhds 0] upperL := by
    filter_upwards [] with p
    simp only [upperL, sixNodeSignedEndpointUpperRawRecoveredPrimary,
      sixNodeSignedEndpointUpperRawRegularizedPrincipal,
      sixNodeSignedEndpointUpperRawRecoveryUnit,
      sixNodeSignedEndpointUpperRawColonPack,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients]
    rw [sixNodeSignedEndpointWeight_neg_lower]
  have hone : AnalyticAt ℝ one 0 := analyticAt_const
  have hrecovery : ∀ᶠ p : Raw in nhds 0,
      p.2 ^ 2 = one p * oppositeSquare p := by
    filter_upwards [] with p
    simp [one, oppositeSquare]
  obtain ⟨lowerA, lowerB, hlowerAContinuous, hlowerBContinuous,
      _hlowerBase, hlowerFixed, hlowerColon⟩ :=
    exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_locallyContinuous_with_fixed_of_analyticSquareMembership
      (pivot := pivot) (L := lowerL) (d := oppositeSquare) (u := one)
      hord.injective hdet henergy hdetNext henergyNext hfixed hgb hgp
        hcenterGamma hcenterBeta horder hlowerL hlowerLEven
        (by
          change AnalyticPairSquareMembershipAt
            (fun p ↦
              sixNodeSignedEndpointLowerActualAnalyticRawOuterQuotient
                    lam center gamma beta pivot p -
                sixNodeSignedEndpointLowerRawPrimaryNormal
                    lam center gamma beta pivot p * lowerL p)
            (sixNodeSignedEndpointLowerRawPrimaryNormal
              lam center gamma beta pivot)
            (sixNodeSignedEndpointLowerRawOppositeNormal
              lam center gamma beta pivot) 0 at hlowerSquare
          exact hlowerSquare)
        hlowerFace hlowerCancel hone hrecovery
  obtain ⟨upperA, upperB, hupperAContinuous, hupperBContinuous,
      _hupperBase, hupperFixed, hupperColon⟩ :=
    exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_locallyContinuous_with_fixed_of_analyticSquareMembership
      (pivot := pivot) (L := upperL) (d := oppositeSquare) (u := one)
      hord.injective hdet henergy hdetNext henergyNext hfixed hgb hbp
        hcenterGamma hcenterBeta horder hupperL hupperLEven
        (by
          change AnalyticPairSquareMembershipAt
            (fun p ↦
              sixNodeSignedEndpointUpperActualAnalyticRawOuterQuotient
                    lam center gamma beta pivot p -
                sixNodeSignedEndpointUpperRawPrimaryNormal
                    lam center gamma beta pivot p * upperL p)
            (sixNodeSignedEndpointUpperRawPrimaryNormal
              lam center gamma beta pivot)
            (sixNodeSignedEndpointUpperRawOppositeNormal
              lam center gamma beta pivot) 0 at hupperSquare
          exact hupperSquare)
        hupperFace hupperCancel hone hrecovery
  apply data.exists_twoFace_localUniform_actualPrimary_neighborhood_of_localColons
    hord hgamma hbeta hgb hgp hbp horder hcenterGamma hcenterBeta
      hcenterRetained hcenterSum hdet henergy hfixed
      lowerA lowerB upperA upperB hlowerAContinuous hlowerBContinuous
      hupperAContinuous hupperBContinuous hlowerFixed hupperFixed
  · simpa only [oppositeSquare] using hlowerColon
  · simpa only [oppositeSquare] using hupperColon

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
