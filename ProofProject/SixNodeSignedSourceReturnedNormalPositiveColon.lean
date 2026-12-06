module

public import ProofProject.SixNodeSignedSourceReturnedNormalEndpointCoefficient
public import ProofProject.SixNodeSignedSourceReturnedNormalFixedExpansion

@[expose] public section


/-!
# Fixed expansion from the actual endpoint-colon coefficient

This file is the narrow bridge between the two independent pieces of the
collision argument. The analytic-ideal calculation is asked only for the
continuous endpoint-colon identity and the value of its final coefficient.
The endpoint-safe calculation then supplies positivity automatically
and the fixed-multiplier consumer gives the required forward inequality.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 3000000

/-- Lower actual signed-source forward inequality, conditional only on the
endpoint-colon identity and its exact base value. -/
theorem
    eventually_sixNodeSignedEndpointLowerRawReturnedNormal_fixedMultiplier_of_canonicalEndpointColon
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hbase : ∀ i, 0 ≤ base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    {R q :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hR : ContinuousAt R 0) (hR₀ : R 0 = 1)
    (hq : ContinuousAt q 0)
    (hq₀ : q 0 =
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) rho sigma)
    (hcolon : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * R p +
          p.2 ^ 2 *
            sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * q p)
    {m : ℝ} (hm : m < 1) :
    ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p := by
  have hcoeff :=
    sixNodeCanonicalBoundaryFixedSheet_returnedNormalRegularizedTransverseCoefficients_pos
      hord hbase hdet henergy hdetNext henergyNext hfixed hrho hsigma
  have hqPos : 0 < q 0 := by
    rw [hq₀]
    exact hcoeff.1
  exact
    eventually_sixNodeSignedEndpointLowerRawReturnedNormal_fixedMultiplier_of_positiveEndpointColon
      hord.injective hdet henergy.ne' hdetNext henergyNext.ne' hfixed hgb
        hbaseGamma hbaseBeta hR hR₀ hq hqPos hcolon hm

/-- Reflected actual signed-source forward inequality. -/
theorem
    eventually_sixNodeSignedEndpointUpperRawReturnedNormal_fixedMultiplier_of_canonicalEndpointColon
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hbase : ∀ i, 0 ≤ base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    {R q :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hR : ContinuousAt R 0) (hR₀ : R 0 = 1)
    (hq : ContinuousAt q 0)
    (hq₀ : q 0 =
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) rho sigma)
    (hcolon : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p =
        sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p * R p +
          p.2 ^ 2 *
            sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * q p)
    {m : ℝ} (hm : m < 1) :
    ∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot p := by
  have hcoeff :=
    sixNodeCanonicalBoundaryFixedSheet_returnedNormalRegularizedTransverseCoefficients_pos
      hord hbase hdet henergy hdetNext henergyNext hfixed hrho hsigma
  have hqPos : 0 < q 0 := by
    rw [hq₀]
    exact hcoeff.2
  exact
    eventually_sixNodeSignedEndpointUpperRawReturnedNormal_fixedMultiplier_of_positiveEndpointColon
      hord.injective hdet henergy.ne' hdetNext henergyNext.ne' hfixed hgb
        hbaseGamma hbaseBeta hR hR₀ hq hqPos hcolon hm

end

end ProofProject
