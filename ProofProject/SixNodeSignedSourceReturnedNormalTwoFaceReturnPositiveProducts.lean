module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnClosure
public import ProofProject.SixNodeSignedSourceReturnedNormalCanonicalForward
public import ProofProject.SmoothPuncturedAmplitudeExtension

@[expose] public section


/-!
# Transverse product identities in signed-amplitude coordinates

The coefficient the boundary estimates multiplies the opposite
root gap. In the signed endpoint chart that gap is represented by the
square of the omitted amplitude times a positive recovery unit. Thus the
quantity which extends to the corner is the product of the recovery unit
and the transverse signed-amplitude coefficient.

This module gives the exact product form needed by the proof. It avoids
imposing an artificial normalization on the signed amplitude, and consumes
only the resulting strict positivity in the fixed-forward argument.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 4000000

/-! ## Normalization and endpoint extension -/

/-- Convert the coefficient of an amplitude-square term to the coefficient
of the corresponding root-gap term.  This is the exact scalar cancellation
behind `y² = d * unit`: no normalization of the signed amplitude is assumed. -/
theorem recoveryUnit_mul_amplitudeSquareCoefficient_eq_gapCoefficient
    {amplitude gap unit normal amplitudeCoeff gapCoeff : ℝ}
    (hrecovery : amplitude ^ 2 = gap * unit)
    (hgap : gap ≠ 0) (hnormal : normal ≠ 0)
    (hidentity : amplitude ^ 2 * normal ^ 2 * amplitudeCoeff =
      gap * normal ^ 2 * gapCoeff) :
    unit * amplitudeCoeff = gapCoeff := by
  have hfactor : gap * normal ^ 2 ≠ 0 :=
    mul_ne_zero hgap (pow_ne_zero 2 hnormal)
  apply mul_left_cancel₀ hfactor
  calc
    (gap * normal ^ 2) * (unit * amplitudeCoeff) =
        amplitude ^ 2 * normal ^ 2 * amplitudeCoeff := by
      rw [hrecovery]
      ring
    _ = gap * normal ^ 2 * gapCoeff := hidentity
    _ = (gap * normal ^ 2) * gapCoeff := by ring

/-- A product identity proved on the punctured positive sheet extends to
the zero-amplitude, zero-normal corner by continuity. -/
theorem endpoint_recoveryUnit_mul_amplitudeCoefficient_eq_of_punctured
    {unit amplitudeCoeff gapCoeff :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    (hamplitude₀ : target₀.1 = 0)
    (hnormal₀ : target₀.2.2 = 0)
    (hunit : ContinuousAt unit target₀)
    (hamplitudeCoeff : ContinuousAt amplitudeCoeff target₀)
    (hgapCoeff : ContinuousAt gapCoeff target₀)
    (heq : ∀ᶠ t in nhds target₀, t.2.2 = 0 →
      t.1.1 ≠ 0 → t.1.2 ≠ 0 →
        unit t * amplitudeCoeff t = gapCoeff t) :
    unit target₀ * amplitudeCoeff target₀ = gapCoeff target₀ := by
  exact eq_at_zeroAmplitude_zeroNormal_of_eventually_eq_punctured
    hamplitude₀ hnormal₀ (hunit.mul hamplitudeCoeff) hgapCoeff heq

/-! ## The canonical coefficient before normalization -/

/-- The simultaneous canonical endpoint-colon output constructed from the
core data. Unlike the `...Pair` wrapper, this records
the actual signed-amplitude coefficients at the corner, before multiplying
by the two positive amplitude-to-gap recovery units. -/
structure SixNodeSignedEndpointCanonicalReturnedNormalPairCore
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) where
  lowerR :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerQ :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperR :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  upperQ :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ
  lowerR_continuousAt : ContinuousAt lowerR 0
  lowerQ_continuousAt : ContinuousAt lowerQ 0
  lowerQ_continuous : Continuous lowerQ
  lowerR_zero : lowerR 0 = 1
  lowerQ_zero : lowerQ 0 =
    fderiv ℝ d.lowerColonAmp 0 (0, 1)
  lower_identity : ∀ᶠ p in nhds 0,
    sixNodeSignedEndpointLowerRawReturnedNormal
          lam base gamma beta pivot p =
      sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p * lowerR p +
        p.2 ^ 2 *
          sixNodeSignedEndpointLowerRawOppositeNormal
            lam base gamma beta pivot p ^ 2 * lowerQ p
  upperR_continuousAt : ContinuousAt upperR 0
  upperQ_continuousAt : ContinuousAt upperQ 0
  upperQ_continuous : Continuous upperQ
  upperR_zero : upperR 0 = 1
  upperQ_zero : upperQ 0 =
    fderiv ℝ d.upperColonAmp 0 (0, 1)
  upper_identity : ∀ᶠ p in nhds 0,
    sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot p =
      sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p * upperR p +
        p.2 ^ 2 *
          sixNodeSignedEndpointUpperRawOppositeNormal
            lam base gamma beta pivot p ^ 2 * upperQ p

/-- The core data canonically produces the two continuous
amplitude-square coefficients. No value is used here. -/
theorem
    nonempty_sixNodeSignedEndpointCanonicalReturnedNormalPairCore_of_twoFaceReturnCoreData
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
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) :
    Nonempty (SixNodeSignedEndpointCanonicalReturnedNormalPairCore
      lam base gamma beta pivot d) := by
  let lowerF := sixNodeSignedEndpointLowerRawReturnedNormal
    lam base gamma beta pivot
  let lowerZ := sixNodeSignedEndpointLowerRawPrimaryNormal
    lam base gamma beta pivot
  let lowerS := sixNodeSignedEndpointLowerRawOppositeNormal
    lam base gamma beta pivot
  let upperF := sixNodeSignedEndpointUpperRawReturnedNormal
    lam base gamma beta pivot
  let upperZ := sixNodeSignedEndpointUpperRawPrimaryNormal
    lam base gamma beta pivot
  let upperS := sixNodeSignedEndpointUpperRawOppositeNormal
    lam base gamma beta pivot
  have hlowerZ : ContinuousAt lowerZ 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hlowerS : ContinuousAt lowerS 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hupperZ : ContinuousAt upperZ 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hupperS : ContinuousAt upperS 0 :=
    (analyticAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hnormZero := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  have hlowerFEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        lowerF (p.1, -p.2)) =ᶠ[nhds 0] lowerF := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointReturnedMovingNormals_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2).1
  have hlowerZEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        lowerZ (p.1, -p.2)) =ᶠ[nhds 0] lowerZ := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointLowerRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hlowerSEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        lowerS (p.1, -p.2)) =ᶠ[nhds 0] lowerS := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2).2
  have hupperFEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        upperF (p.1, -p.2)) =ᶠ[nhds 0] upperF := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointReturnedMovingNormals_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2).2
  have hupperZEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        upperZ (p.1, -p.2)) =ᶠ[nhds 0] upperZ := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointUpperRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hupperSEven :
      (fun p :
          (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        upperS (p.1, -p.2)) =ᶠ[nhds 0] upperS := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2).1
  have hcenter :
      ((0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ),
          (0 : ℝ)) =
        (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :=
    rfl
  obtain ⟨lowerR, lowerQ, hlowerR, hlowerQ, hlowerRZero,
      hlowerQZero, hlowerIdentity⟩ :=
    exists_continuousAt_even_quadratic_sq_colon_with_transverse_base
      (p₀ := (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
      (by simpa only [hcenter] using hlowerZ)
      (by simpa only [hcenter] using hlowerS)
      (by simpa only [hcenter] using d.lowerQuad_continuousAt)
      (by simpa only [hcenter] using d.lowerCross_continuousAt)
      (by simpa only [hcenter] using d.lowerColonAmp_contDiffAt)
      (by simpa only [hcenter] using d.lowerColonPrimary_continuousAt)
      (by simpa only [hcenter, lowerZ] using hnormZero.1)
      (by simpa only [hcenter, lowerS] using hnormZero.2.1)
      (by simpa only [hcenter, lowerF, lowerZ, lowerS] using
        d.lower_intrinsicSquare)
      (by simpa only [hcenter, lowerZ] using d.lower_reducedColon)
      (by simpa only [hcenter] using hlowerFEven)
      (by simpa only [hcenter] using hlowerZEven)
      (by simpa only [hcenter] using hlowerSEven)
  simp only [hcenter] at hlowerR hlowerQ hlowerRZero hlowerQZero hlowerIdentity
  obtain ⟨upperR, upperQ, hupperR, hupperQ, hupperRZero,
      hupperQZero, hupperIdentity⟩ :=
    exists_continuousAt_even_quadratic_sq_colon_with_transverse_base
      (p₀ := (0 : sixNodeSignedEndpointRetainedTangent gamma beta × ℝ))
      (by simpa only [hcenter] using hupperZ)
      (by simpa only [hcenter] using hupperS)
      (by simpa only [hcenter] using d.upperQuad_continuousAt)
      (by simpa only [hcenter] using d.upperCross_continuousAt)
      (by simpa only [hcenter] using d.upperColonAmp_contDiffAt)
      (by simpa only [hcenter] using d.upperColonPrimary_continuousAt)
      (by simpa only [hcenter, upperZ] using hnormZero.2.2.1)
      (by simpa only [hcenter, upperS] using hnormZero.2.2.2)
      (by simpa only [hcenter, upperF, upperZ, upperS] using
        d.upper_intrinsicSquare)
      (by simpa only [hcenter, upperZ] using d.upper_reducedColon)
      (by simpa only [hcenter] using hupperFEven)
      (by simpa only [hcenter] using hupperZEven)
      (by simpa only [hcenter] using hupperSEven)
  simp only [hcenter] at hupperR hupperQ hupperRZero hupperQZero hupperIdentity
  refine ⟨{
    lowerR := lowerR
    lowerQ := lowerQ
    upperR := upperR
    upperQ := upperQ
    lowerR_continuousAt := hlowerR
    lowerQ_continuousAt := hlowerQ.continuousAt
    lowerQ_continuous := hlowerQ
    lowerR_zero := hlowerRZero
    lowerQ_zero := hlowerQZero
    lower_identity := by
      simpa only [lowerF, lowerZ, lowerS] using hlowerIdentity
    upperR_continuousAt := hupperR
    upperQ_continuousAt := hupperQ.continuousAt
    upperQ_continuous := hupperQ
    upperR_zero := hupperRZero
    upperQ_zero := hupperQZero
    upper_identity := by
      simpa only [upperF, upperZ, upperS] using hupperIdentity }⟩

/-- The product form of transverse product identities implies positivity of both transverse
signed-amplitude coefficients. -/
theorem
    SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData.transverseDerivatives_pos_of_transverseProduct_products
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {rho sigma lowerUnit upperUnit : ℝ}
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot)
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
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hlowerUnit : 0 < lowerUnit)
    (hupperUnit : 0 < upperUnit)
    (hlower : lowerUnit * fderiv ℝ d.lowerColonAmp 0 (0, 1) =
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) rho sigma)
    (hupper : upperUnit * fderiv ℝ d.upperColonAmp 0 (0, 1) =
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) rho sigma) :
    0 < fderiv ℝ d.lowerColonAmp 0 (0, 1) ∧
      0 < fderiv ℝ d.upperColonAmp 0 (0, 1) := by
  have hcoeff :=
    sixNodeCanonicalBoundaryFixedSheet_returnedNormalRegularizedTransverseCoefficients_pos
      hord hbase hdet henergy hdetNext henergyNext hfixed hrho hsigma
  constructor
  · have hproduct :
        0 < lowerUnit * fderiv ℝ d.lowerColonAmp 0 (0, 1) := by
      rw [hlower]
      exact hcoeff.1
    nlinarith
  · have hproduct :
        0 < upperUnit * fderiv ℝ d.upperColonAmp 0 (0, 1) := by
      rw [hupper]
      exact hcoeff.2
    nlinarith

/-- The correctly normalized products are already sufficient for
the two fixed-multiplier forward inequalities. No exact identification of
the raw signed-amplitude coefficient with the gap coefficient is needed. -/
theorem
    SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData.eventually_forward_of_transverseProduct_products
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {rho sigma lowerUnit upperUnit m : ℝ}
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot)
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
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hlowerUnit : 0 < lowerUnit)
    (hupperUnit : 0 < upperUnit)
    (hlower : lowerUnit * fderiv ℝ d.lowerColonAmp 0 (0, 1) =
      sixNodeLowerReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) rho sigma)
    (hupper : upperUnit * fderiv ℝ d.upperColonAmp 0 (0, 1) =
      sixNodeUpperReturnedNormalRegularizedTransverseCoefficient
        lam (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
          (threeStepWeightEnergy lam base) rho sigma)
    (hm : m < 1) :
    (∀ᶠ p in nhds 0,
      0 ≤ sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p →
        m * sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p ≤
          sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot p) ∧
      ∀ᶠ p in nhds 0,
        0 ≤ sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p →
          m * sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p ≤
            sixNodeSignedEndpointUpperRawReturnedNormal
              lam base gamma beta pivot p := by
  obtain ⟨hlowerPos, hupperPos⟩ :=
    d.transverseDerivatives_pos_of_transverseProduct_products
      hord hbase hdet henergy hdetNext henergyNext hfixed hrho hsigma
        hlowerUnit hupperUnit hlower hupper
  constructor
  · exact
      eventually_sixNodeSignedEndpointLowerRawReturnedNormal_fixedMultiplier_of_intrinsicSquare_and_reducedColon
        hord.injective hdet henergy.ne' hdetNext henergyNext.ne' hfixed
          hgb hbaseGamma hbaseBeta d.lowerQuad_continuousAt
          d.lowerCross_continuousAt d.lowerColonAmp_contDiffAt
          d.lowerColonPrimary_continuousAt d.lower_intrinsicSquare
          d.lower_reducedColon hlowerPos hm
  · exact
      eventually_sixNodeSignedEndpointUpperRawReturnedNormal_fixedMultiplier_of_intrinsicSquare_and_reducedColon
        hord.injective hdet henergy.ne' hdetNext henergyNext.ne' hfixed
          hgb hbaseGamma hbaseBeta d.upperQuad_continuousAt
          d.upperCross_continuousAt d.upperColonAmp_contDiffAt
          d.upperColonPrimary_continuousAt d.upper_intrinsicSquare
          d.upper_reducedColon hupperPos hm

end

end ProofProject
