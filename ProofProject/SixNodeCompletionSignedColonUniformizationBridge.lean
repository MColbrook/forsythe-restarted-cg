module

public import ProofProject.SixNodeSignedEndpointMovingNormalPrincipalSigns
public import ProofProject.SixNodeSignedFaceCompactCoefficientBounds

@[expose] public section


/-!
# From signed colon coefficients to completion signed-face control

The analytic signed-amplitude construction naturally produces four scalar
coefficient sequences: the lower and upper primary coefficients and the two
transverse coefficients.  The completion API, by contrast, asks for a
four-variable polynomial presentation and a chosen promoted factorization.

Exact scalar colon equations generate the polynomial presentation, its
promoted factors, and its realization. The uniform analytic hypotheses
represent the four scalar sequences by continuous functions on one compact
tube and bound the difference between the two primary functions and their
zero-section values.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

set_option maxHeartbeats 2000000

/-- On the strict lower root interval, the completion principal is
the endpoint-regularized coefficient used by the signed chart. -/
theorem sixNodeLowerRootPrincipalCoefficient_eq_endpointRegularized
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hrs : rho ≠ sigma)
    (hd : sixNodeLowerRootGapWeight lam rho ≠ 0) :
    sixNodeLowerRootPrincipalCoefficient lam w rho sigma =
      sixNodeLowerRootRegularizedPrincipalCoefficient lam w rho sigma := by
  simpa [sixNodeLowerRootRegularizedPrincipalCoefficient] using
    sixNodeLowerRootPrincipalCoefficient_eq_regularized hH hrs hd

/-- Reflected upper identification. -/
theorem sixNodeUpperRootPrincipalCoefficient_eq_endpointRegularized
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hrs : rho ≠ sigma)
    (hd : sixNodeUpperRootGapWeight lam sigma ≠ 0) :
    sixNodeUpperRootPrincipalCoefficient lam w rho sigma =
      sixNodeUpperRootRegularizedPrincipalCoefficient lam w rho sigma := by
  simpa [sixNodeUpperRootRegularizedPrincipalCoefficient] using
    sixNodeUpperRootPrincipalCoefficient_eq_regularized hH hrs hd

namespace SixNodePseudoOrbitFactorSequenceData

/-! ## Canonical polynomial realization of scalar colon equations -/

/-- A scalar embedded as a constant four-variable one-face polynomial. -/
def signedColonConstantPolynomial (c : ℝ) :
    SixNodeOneFaceRootIncrementPolynomial ℝ :=
  Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C c)))

/-- The canonical polynomial presentation attached to four scalar colon
coefficient sequences. -/
def scalarColonPolynomialPresentation
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ) :
    JointSignedFacePolynomialPresentation where
  lowerF n := sixNodeOneFaceOuterEndpointVar *
    (sixNodeCollisionPrimaryVar *
        signedColonConstantPolynomial (lowerPrimary n) +
      sixNodeCollisionEndpointVar * sixNodeCollisionSecondaryVar ^ 2 *
        signedColonConstantPolynomial (lowerTransverse n))
  lowerG n :=
    sixNodeCollisionPrimaryVar *
        signedColonConstantPolynomial (lowerPrimary n) +
      sixNodeCollisionEndpointVar * sixNodeCollisionSecondaryVar ^ 2 *
        signedColonConstantPolynomial (lowerTransverse n)
  lowerL n := signedColonConstantPolynomial (lowerPrimary n)
  lowerA₂ _ := 0
  lowerB₂ _ := 0
  lowerC₂ n := sixNodeCollisionEndpointVar *
    signedColonConstantPolynomial (lowerTransverse n)
  upperF n := sixNodeOneFaceOuterEndpointVar *
    (sixNodeCollisionPrimaryVar *
        signedColonConstantPolynomial (upperPrimary n) +
      sixNodeCollisionEndpointVar * sixNodeCollisionSecondaryVar ^ 2 *
        signedColonConstantPolynomial (upperTransverse n))
  upperG n :=
    sixNodeCollisionPrimaryVar *
        signedColonConstantPolynomial (upperPrimary n) +
      sixNodeCollisionEndpointVar * sixNodeCollisionSecondaryVar ^ 2 *
        signedColonConstantPolynomial (upperTransverse n)
  upperL n := signedColonConstantPolynomial (upperPrimary n)
  upperA₂ _ := 0
  upperB₂ _ := 0
  upperC₂ n := sixNodeCollisionEndpointVar *
    signedColonConstantPolynomial (upperTransverse n)
  lower_outer _ := rfl
  lower_jet n := by
    ring
  lower_opposite_face n := by
    simp [sixNodeCollisionFace, sixNodeCollisionPrimaryVar,
      sixNodeCollisionEndpointVar]
  upper_outer _ := rfl
  upper_jet n := by
    ring
  upper_opposite_face n := by
    simp [sixNodeCollisionFace, sixNodeCollisionPrimaryVar,
      sixNodeCollisionEndpointVar]

/-- The promoted factors of the canonical scalar presentation are the
constant primary and transverse polynomials themselves. -/
def scalarColonPromotedFactors
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ) :
    JointSignedFacePolynomialPresentation.PromotedFactors
      (scalarColonPolynomialPresentation lowerPrimary upperPrimary
        lowerTransverse upperTransverse) where
  lowerR n := signedColonConstantPolynomial (lowerPrimary n)
  lowerQ n := signedColonConstantPolynomial (lowerTransverse n)
  upperR n := signedColonConstantPolynomial (upperPrimary n)
  upperQ n := signedColonConstantPolynomial (upperTransverse n)
  lower_factor _ := rfl
  lower_origin _ := rfl
  upper_factor _ := rfl
  upper_origin _ := rfl

@[simp] theorem sixNodeOneFaceRootIncrementEval_signedColonConstantPolynomial
    (c dRho dSigma zRho zSigma : ℝ) :
    sixNodeOneFaceRootIncrementEval (signedColonConstantPolynomial c)
      dRho dSigma zRho zSigma = c := by
  simp [sixNodeOneFaceRootIncrementEval, signedColonConstantPolynomial]

@[simp] theorem scalarColonPromotedFactors_lowerPrimaryEval
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    (n : ℕ) :
    JointSignedFacePolynomialPresentation.lowerPrimaryEval data
      (scalarColonPromotedFactors lowerPrimary upperPrimary
        lowerTransverse upperTransverse) n = lowerPrimary n := by
  simp [JointSignedFacePolynomialPresentation.lowerPrimaryEval,
    scalarColonPromotedFactors]

@[simp] theorem scalarColonPromotedFactors_upperPrimaryEval
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    (n : ℕ) :
    JointSignedFacePolynomialPresentation.upperPrimaryEval data
      (scalarColonPromotedFactors lowerPrimary upperPrimary
        lowerTransverse upperTransverse) n = upperPrimary n := by
  simp [JointSignedFacePolynomialPresentation.upperPrimaryEval,
    scalarColonPromotedFactors]

@[simp] theorem scalarColonPromotedFactors_lowerTransverseEval
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    (n : ℕ) :
    JointSignedFacePolynomialPresentation.lowerTransverseEval data
      (scalarColonPromotedFactors lowerPrimary upperPrimary
        lowerTransverse upperTransverse) n = lowerTransverse n := by
  simp [JointSignedFacePolynomialPresentation.lowerTransverseEval,
    scalarColonPromotedFactors]

@[simp] theorem scalarColonPromotedFactors_upperTransverseEval
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    (n : ℕ) :
    JointSignedFacePolynomialPresentation.upperTransverseEval data
      (scalarColonPromotedFactors lowerPrimary upperPrimary
        lowerTransverse upperTransverse) n = upperTransverse n := by
  simp [JointSignedFacePolynomialPresentation.upperTransverseEval,
    scalarColonPromotedFactors]

@[simp] theorem scalarColonPolynomialPresentation_lowerF_eval
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    (n : ℕ) (dRho dSigma zRho zSigma : ℝ) :
    sixNodeOneFaceRootIncrementEval
        ((scalarColonPolynomialPresentation lowerPrimary upperPrimary
          lowerTransverse upperTransverse).lowerF n)
        dRho dSigma zRho zSigma =
      dRho * (zRho * lowerPrimary n +
        dSigma * zSigma ^ 2 * lowerTransverse n) := by
  simp [scalarColonPolynomialPresentation,
    sixNodeOneFaceRootIncrementEval, sixNodeOneFaceOuterEndpointVar,
    sixNodeCollisionPrimaryVar, sixNodeCollisionEndpointVar,
    sixNodeCollisionSecondaryVar, signedColonConstantPolynomial,
    Polynomial.eval₂_pow]

@[simp] theorem scalarColonPolynomialPresentation_upperF_eval
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    (n : ℕ) (dSigma dRho zSigma zRho : ℝ) :
    sixNodeOneFaceRootIncrementEval
        ((scalarColonPolynomialPresentation lowerPrimary upperPrimary
          lowerTransverse upperTransverse).upperF n)
        dSigma dRho zSigma zRho =
      dSigma * (zSigma * upperPrimary n +
        dRho * zRho ^ 2 * upperTransverse n) := by
  simp [scalarColonPolynomialPresentation,
    sixNodeOneFaceRootIncrementEval, sixNodeOneFaceOuterEndpointVar,
    sixNodeCollisionPrimaryVar, sixNodeCollisionEndpointVar,
    sixNodeCollisionSecondaryVar, signedColonConstantPolynomial,
    Polynomial.eval₂_pow]

/-- Exact scalar lower/upper colon equations are already sufficient to
construct the completion polynomial realization. -/
theorem scalarColonPolynomialRealization_of_jointEquations
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    (hlower : ∀ n,
      sixNodeLowerRootGapWeight lam (rho n) *
          (data.lowerIncomingNormal n * lowerPrimary n +
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 * lowerTransverse n) =
        sixNodeJointActualReturnedLowerRoot hord.injective
            (base n) (center n) (rho n) (sigma n)
            ![data.lowerIncomingNormal n, data.upperIncomingNormal n] -
          rho n)
    (hupper : ∀ n,
      sixNodeUpperRootGapWeight lam (sigma n) *
          (data.upperIncomingNormal n * upperPrimary n +
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 * upperTransverse n) =
        sixNodeJointActualReturnedUpperRoot hord.injective
            (base n) (center n) (rho n) (sigma n)
            ![data.lowerIncomingNormal n, data.upperIncomingNormal n] -
          sigma n) :
    JointSignedFacePolynomialRealization hord data base center
      (scalarColonPolynomialPresentation lowerPrimary upperPrimary
        lowerTransverse upperTransverse) where
  lower_eval n := by
    rw [scalarColonPolynomialPresentation_lowerF_eval]
    exact hlower n
  upper_eval n := by
    rw [scalarColonPolynomialPresentation_upperF_eval]
    exact hupper n

/-- Sequence form: scalar equations for the labelled returned roots
give a realization once the available joint reconstruction is
supplied. -/
theorem scalarColonPolynomialRealization_of_returnEquations
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam w base)
    (joint : SixNodeOrbitJointChartData hord.injective hSum base center)
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    (hlower : ∀ n,
      rhoReturn n - rho n =
        sixNodeLowerRootGapWeight lam (rho n) *
          (data.lowerIncomingNormal n * lowerPrimary n +
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 * lowerTransverse n))
    (hupper : ∀ n,
      sigmaReturn n - sigma n =
        sixNodeUpperRootGapWeight lam (sigma n) *
          (data.upperIncomingNormal n * upperPrimary n +
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 * upperTransverse n)) :
    JointSignedFacePolynomialRealization hord data base center
      (scalarColonPolynomialPresentation lowerPrimary upperPrimary
        lowerTransverse upperTransverse) := by
  apply scalarColonPolynomialRealization_of_jointEquations
  · intro n
    rw [data.jointActualReturnedLowerRoot_eq_return
      hord hSum base center baseData joint n]
    exact (hlower n).symm
  · intro n
    rw [data.jointActualReturnedUpperRoot_eq_return
      hord hSum base center baseData joint n]
    exact (hupper n).symm

/-! ## Uniform coefficient bounds in scalar form -/

/-- For the canonical scalar presentation, `UniformCoefficientBounds` is
exactly a common transverse bound plus the two primary closeness estimates.
No quotient-choice continuity remains in this interface. -/
theorem scalarColonUniformCoefficientBounds
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    {crossBound : ℝ} (hcross : 0 ≤ crossBound)
    (hlowerTransverse : ∀ n, |lowerTransverse n| ≤ crossBound)
    (hupperTransverse : ∀ n, |upperTransverse n| ≤ crossBound)
    (hlowerPrimary : ∀ n,
      |lowerPrimary n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeLowerRootPrincipalRate lam / 2)
    (hupperPrimary : ∀ n,
      |upperPrimary n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeUpperRootPrincipalRate lam / 2) :
    JointSignedFacePolynomialPresentation.UniformCoefficientBounds
      data base
      (scalarColonPolynomialPresentation lowerPrimary upperPrimary
        lowerTransverse upperTransverse)
      (scalarColonPromotedFactors lowerPrimary upperPrimary
        lowerTransverse upperTransverse) := by
  refine ⟨crossBound, hcross, ?_, ?_, ?_, ?_⟩
  · simpa using hlowerTransverse
  · simpa using hupperTransverse
  · simpa using hlowerPrimary
  · simpa using hupperPrimary

/-- Compactness supplies the two transverse bounds for the canonical scalar
presentation.  Consequently only the two primary closeness estimates remain
as analytic hypotheses. -/
theorem scalarColonUniformCoefficientBounds_of_compact_transverse
    {X : Type*} [TopologicalSpace X]
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    {K : Set X} (hK : IsCompact K) (point : ℕ → X)
    (hpoint : ∀ n, point n ∈ K)
    (lowerTransverseContinuous upperTransverseContinuous : X → ℝ)
    (hlowerContinuous : ContinuousOn lowerTransverseContinuous K)
    (hupperContinuous : ContinuousOn upperTransverseContinuous K)
    (hlowerIdentify : ∀ n,
      lowerTransverse n = lowerTransverseContinuous (point n))
    (hupperIdentify : ∀ n,
      upperTransverse n = upperTransverseContinuous (point n))
    (hlowerPrimary : ∀ n,
      |lowerPrimary n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeLowerRootPrincipalRate lam / 2)
    (hupperPrimary : ∀ n,
      |upperPrimary n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeUpperRootPrincipalRate lam / 2) :
    JointSignedFacePolynomialPresentation.UniformCoefficientBounds
      data base
      (scalarColonPolynomialPresentation lowerPrimary upperPrimary
        lowerTransverse upperTransverse)
      (scalarColonPromotedFactors lowerPrimary upperPrimary
        lowerTransverse upperTransverse) := by
  apply JointSignedFacePolynomialPresentation.uniformCoefficientBounds_of_compact_continuousTransverse
    data base
      (scalarColonPromotedFactors lowerPrimary upperPrimary
        lowerTransverse upperTransverse)
      hK point hpoint lowerTransverseContinuous upperTransverseContinuous
      hlowerContinuous hupperContinuous
  · intro n
    simpa using hlowerIdentify n
  · intro n
    simpa using hupperIdentify n
  · intro n
    simpa using hlowerPrimary n
  · intro n
    simpa using hupperPrimary n

/-- Reduction from a continuous scalar colon realization to the
uniform current/return normal form consumed by the convergence argument.
After this theorem, the only non-chart inputs are the exact two scalar colon
equations, compact continuity of the transverse coefficients, and the two
primary half-rate estimates. -/
theorem nonempty_uniformCurrentReturnRootNormalForm_of_scalarColon
    {X : Type*} [TopologicalSpace X]
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam w base)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsource : ∀ n (z : SixNodeProbabilityTangent), ‖z‖ < epsilon →
      SixNodeJointChartSource hord.injective (center n)
        (base n : Fin 6 → ℝ) z)
    (hsmall : ∀ n,
      ‖SixNodeOrbitJointBaseData.tangent hSum base n‖ < epsilon)
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    (hlower : ∀ n,
      rhoReturn n - rho n =
        sixNodeLowerRootGapWeight lam (rho n) *
          (data.lowerIncomingNormal n * lowerPrimary n +
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 * lowerTransverse n))
    (hupper : ∀ n,
      sigmaReturn n - sigma n =
        sixNodeUpperRootGapWeight lam (sigma n) *
          (data.upperIncomingNormal n * upperPrimary n +
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 * upperTransverse n))
    {K : Set X} (hK : IsCompact K) (point : ℕ → X)
    (hpoint : ∀ n, point n ∈ K)
    (lowerTransverseContinuous upperTransverseContinuous : X → ℝ)
    (hlowerContinuous : ContinuousOn lowerTransverseContinuous K)
    (hupperContinuous : ContinuousOn upperTransverseContinuous K)
    (hlowerIdentify : ∀ n,
      lowerTransverse n = lowerTransverseContinuous (point n))
    (hupperIdentify : ∀ n,
      upperTransverse n = upperTransverseContinuous (point n))
    (hlowerPrimary : ∀ n,
      |lowerPrimary n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeLowerRootPrincipalRate lam / 2)
    (hupperPrimary : ∀ n,
      |upperPrimary n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeUpperRootPrincipalRate lam / 2) :
    Nonempty (UniformCurrentReturnRootNormalForm hord data) := by
  let presentation := scalarColonPolynomialPresentation
    lowerPrimary upperPrimary lowerTransverse upperTransverse
  let promoted := scalarColonPromotedFactors
    lowerPrimary upperPrimary lowerTransverse upperTransverse
  have realization : JointSignedFacePolynomialRealization
      hord data base center presentation := by
    exact scalarColonPolynomialRealization_of_returnEquations
      hord data hSum base center baseData
        (sixNodeOrbitJointChartData_of_sourceTube hsource hsmall)
        lowerPrimary upperPrimary lowerTransverse upperTransverse
        hlower hupper
  have bounds : JointSignedFacePolynomialPresentation.UniformCoefficientBounds
      data base presentation promoted := by
    exact scalarColonUniformCoefficientBounds_of_compact_transverse
      data base lowerPrimary upperPrimary lowerTransverse upperTransverse
      hK point hpoint lowerTransverseContinuous upperTransverseContinuous
      hlowerContinuous hupperContinuous hlowerIdentify hupperIdentify
      hlowerPrimary hupperPrimary
  exact JointSignedFacePolynomialPresentation.nonempty_uniformCurrentReturnRootNormalForm_of_sourceTube_and_signedFaceBounds
    hord data hSum base center baseData hepsilon hsource hsmall
      presentation realization promoted bounds

/-- Finite-cover-friendly variant of the preceding reduction.  It accepts
one already assembled maximum for the transverse coefficients, so local
signed-chart quotient functions need not be glued into a global continuous
choice across chart overlaps. -/
theorem nonempty_uniformCurrentReturnRootNormalForm_of_scalarColon_bounds
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam w base)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsource : ∀ n (z : SixNodeProbabilityTangent), ‖z‖ < epsilon →
      SixNodeJointChartSource hord.injective (center n)
        (base n : Fin 6 → ℝ) z)
    (hsmall : ∀ n,
      ‖SixNodeOrbitJointBaseData.tangent hSum base n‖ < epsilon)
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    (hlower : ∀ n,
      rhoReturn n - rho n =
        sixNodeLowerRootGapWeight lam (rho n) *
          (data.lowerIncomingNormal n * lowerPrimary n +
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 * lowerTransverse n))
    (hupper : ∀ n,
      sigmaReturn n - sigma n =
        sixNodeUpperRootGapWeight lam (sigma n) *
          (data.upperIncomingNormal n * upperPrimary n +
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 * upperTransverse n))
    {crossBound : ℝ} (hcross : 0 ≤ crossBound)
    (hlowerTransverse : ∀ n, |lowerTransverse n| ≤ crossBound)
    (hupperTransverse : ∀ n, |upperTransverse n| ≤ crossBound)
    (hlowerPrimary : ∀ n,
      |lowerPrimary n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeLowerRootPrincipalRate lam / 2)
    (hupperPrimary : ∀ n,
      |upperPrimary n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeUpperRootPrincipalRate lam / 2) :
    Nonempty (UniformCurrentReturnRootNormalForm hord data) := by
  let presentation := scalarColonPolynomialPresentation
    lowerPrimary upperPrimary lowerTransverse upperTransverse
  let promoted := scalarColonPromotedFactors
    lowerPrimary upperPrimary lowerTransverse upperTransverse
  have realization : JointSignedFacePolynomialRealization
      hord data base center presentation := by
    exact scalarColonPolynomialRealization_of_returnEquations
      hord data hSum base center baseData
        (sixNodeOrbitJointChartData_of_sourceTube hsource hsmall)
        lowerPrimary upperPrimary lowerTransverse upperTransverse
        hlower hupper
  have bounds : JointSignedFacePolynomialPresentation.UniformCoefficientBounds
      data base presentation promoted := by
    exact scalarColonUniformCoefficientBounds data base
      lowerPrimary upperPrimary lowerTransverse upperTransverse
      hcross hlowerTransverse hupperTransverse hlowerPrimary hupperPrimary
  exact JointSignedFacePolynomialPresentation.nonempty_uniformCurrentReturnRootNormalForm_of_sourceTube_and_signedFaceBounds
    hord data hSum base center baseData hepsilon hsource hsmall
      presentation realization promoted bounds

end SixNodePseudoOrbitFactorSequenceData

/-! ## Recovering current-gap scalar coefficients from a signed colon germ -/

/-- The recovered lower primary coefficient: endpoint recovery unit times
the signed-colon primary germ. -/
def SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredLowerPrimary
    {deltaRho deltaSigma :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    {lowerPrincipal upperPrincipal : ℝ}
    (division : SixNodeSignedEndpointMovingNormalLocalColonDivision
      deltaRho deltaSigma target₀ lowerPrincipal upperPrincipal)
    (lowerUnit : SixNodeSignedEndpointParameterizedTarget → ℝ) :
    SixNodeSignedEndpointParameterizedTarget → ℝ :=
  fun t ↦ lowerUnit t * division.lowerA t

/-- The recovered upper primary coefficient. -/
def SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredUpperPrimary
    {deltaRho deltaSigma :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    {lowerPrincipal upperPrincipal : ℝ}
    (division : SixNodeSignedEndpointMovingNormalLocalColonDivision
      deltaRho deltaSigma target₀ lowerPrincipal upperPrincipal)
    (upperUnit : SixNodeSignedEndpointParameterizedTarget → ℝ) :
    SixNodeSignedEndpointParameterizedTarget → ℝ :=
  fun t ↦ upperUnit t * division.upperA t

/-- The lower transverse coefficient after recovering both endpoint gaps. -/
def SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredLowerTransverse
    {deltaRho deltaSigma :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    {lowerPrincipal upperPrincipal : ℝ}
    (division : SixNodeSignedEndpointMovingNormalLocalColonDivision
      deltaRho deltaSigma target₀ lowerPrincipal upperPrincipal)
    (lowerUnit upperUnit :
      SixNodeSignedEndpointParameterizedTarget → ℝ) :
    SixNodeSignedEndpointParameterizedTarget → ℝ :=
  fun t ↦ lowerUnit t * upperUnit t * division.lowerB t

/-- The reflected upper transverse coefficient. -/
def SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredUpperTransverse
    {deltaRho deltaSigma :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    {lowerPrincipal upperPrincipal : ℝ}
    (division : SixNodeSignedEndpointMovingNormalLocalColonDivision
      deltaRho deltaSigma target₀ lowerPrincipal upperPrincipal)
    (lowerUnit upperUnit :
      SixNodeSignedEndpointParameterizedTarget → ℝ) :
    SixNodeSignedEndpointParameterizedTarget → ℝ :=
  fun t ↦ upperUnit t * lowerUnit t * division.upperB t

/-- All four recovered scalar coefficients are continuous at the corner. -/
theorem
    SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredCoefficients_continuousAt
    {deltaRho deltaSigma :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    {lowerPrincipal upperPrincipal : ℝ}
    (division : SixNodeSignedEndpointMovingNormalLocalColonDivision
      deltaRho deltaSigma target₀ lowerPrincipal upperPrincipal)
    {lowerUnit upperUnit :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    (hlowerUnit : ContinuousAt lowerUnit target₀)
    (hupperUnit : ContinuousAt upperUnit target₀) :
    ContinuousAt (division.recoveredLowerPrimary lowerUnit) target₀ ∧
      ContinuousAt (division.recoveredUpperPrimary upperUnit) target₀ ∧
      ContinuousAt
        (division.recoveredLowerTransverse lowerUnit upperUnit) target₀ ∧
      ContinuousAt
        (division.recoveredUpperTransverse lowerUnit upperUnit) target₀ := by
  exact ⟨hlowerUnit.mul division.lowerA_continuousAt,
    hupperUnit.mul division.upperA_continuousAt,
    (hlowerUnit.mul hupperUnit).mul division.lowerB_continuousAt,
    (hupperUnit.mul hlowerUnit).mul division.upperB_continuousAt⟩

/-- At the corner, the recovered primary functions are exactly recovery
unit times the collision principals. Combined with
`principal_products_of_punctured`, these are the regularized nominal
coefficients required by the compact zero-section theorem above. -/
theorem
    SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredPrimary_base
    {deltaRho deltaSigma :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    {lowerPrincipal upperPrincipal : ℝ}
    (division : SixNodeSignedEndpointMovingNormalLocalColonDivision
      deltaRho deltaSigma target₀ lowerPrincipal upperPrincipal)
    (lowerUnit upperUnit :
      SixNodeSignedEndpointParameterizedTarget → ℝ) :
    division.recoveredLowerPrimary lowerUnit target₀ =
        lowerUnit target₀ * lowerPrincipal ∧
      division.recoveredUpperPrimary upperUnit target₀ =
        upperUnit target₀ * upperPrincipal := by
  constructor
  · exact congrArg (lowerUnit target₀ * ·) division.lowerA_base
  · exact congrArg (upperUnit target₀ * ·) division.upperA_base

/-- The signed-amplitude colon equations descend exactly to the current-gap
scalar colon equations once `x² = dRho * lowerUnit` and
`y² = dSigma * upperUnit` are supplied. -/
theorem
    SixNodeSignedEndpointMovingNormalLocalColonDivision.eventually_recoveredGapColon
    {deltaRho deltaSigma :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    {lowerPrincipal upperPrincipal : ℝ}
    (division : SixNodeSignedEndpointMovingNormalLocalColonDivision
      deltaRho deltaSigma target₀ lowerPrincipal upperPrincipal)
    {dRho dSigma lowerUnit upperUnit :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    (hlowerRecovery : ∀ᶠ t in nhds target₀,
      t.1.1 ^ 2 = dRho t * lowerUnit t)
    (hupperRecovery : ∀ᶠ t in nhds target₀,
      t.1.2 ^ 2 = dSigma t * upperUnit t) :
    ∀ᶠ t in nhds target₀,
      deltaRho t = dRho t *
          (t.2.2 0 * division.recoveredLowerPrimary lowerUnit t +
            dSigma t * t.2.2 1 ^ 2 *
              division.recoveredLowerTransverse lowerUnit upperUnit t) ∧
        deltaSigma t = dSigma t *
          (t.2.2 1 * division.recoveredUpperPrimary upperUnit t +
            dRho t * t.2.2 0 ^ 2 *
              division.recoveredUpperTransverse lowerUnit upperUnit t) := by
  filter_upwards [division.lower_return, division.upper_return,
    hlowerRecovery, hupperRecovery] with t hlower hupper hx hy
  constructor
  · rw [hlower, hx, hy]
    simp only [SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredLowerPrimary,
      SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredLowerTransverse]
    ring
  · rw [hupper, hx, hy]
    simp only [SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredUpperPrimary,
      SixNodeSignedEndpointMovingNormalLocalColonDivision.recoveredUpperTransverse]
    ring

/-- A paired punctured primary calculation, together with the two recovery
identities, produces an continuous recovered-gap colon germ. Its
zero-section primary values are the regularized nominal coefficients, and
its equations already have the scalar shape consumed by the completion
adapter. -/
theorem exists_recoveredGapColonGerm_of_punctured
    {deltaRho deltaSigma dRho dSigma :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    (data : SixNodeSignedEndpointMovingNormalOuterCollisionData
      deltaRho deltaSigma target₀)
    {lowerUnit upperUnit lowerRegularized upperRegularized :
      SixNodeSignedEndpointParameterizedTarget → ℝ}
    (hamplitude₀ : target₀.1 = 0)
    (hnormal₀ : target₀.2.2 = 0)
    (hlowerUnit : ContinuousAt lowerUnit target₀)
    (hupperUnit : ContinuousAt upperUnit target₀)
    (hlowerRegularized : ContinuousAt lowerRegularized target₀)
    (hupperRegularized : ContinuousAt upperRegularized target₀)
    (hpunctured : ∀ᶠ t in nhds target₀, t.2.2 = 0 →
      t.1.1 ≠ 0 → t.1.2 ≠ 0 →
        lowerUnit t *
            (fderiv ℝ data.qRho t)
              (((0, 0), (0, ![1, 0])) :
                SixNodeSignedEndpointParameterizedTarget) =
          lowerRegularized t ∧
        upperUnit t *
            (fderiv ℝ data.qSigma t)
              (((0, 0), (0, ![0, 1])) :
                SixNodeSignedEndpointParameterizedTarget) =
          upperRegularized t)
    (hlowerRecovery : ∀ᶠ t in nhds target₀,
      t.1.1 ^ 2 = dRho t * lowerUnit t)
    (hupperRecovery : ∀ᶠ t in nhds target₀,
      t.1.2 ^ 2 = dSigma t * upperUnit t) :
    ∃ division : SixNodeSignedEndpointMovingNormalLocalColonDivision
        deltaRho deltaSigma target₀
          data.collisionJets.lower.principal
          data.collisionJets.upper.principal,
      ContinuousAt (division.recoveredLowerPrimary lowerUnit) target₀ ∧
      ContinuousAt (division.recoveredUpperPrimary upperUnit) target₀ ∧
      ContinuousAt
        (division.recoveredLowerTransverse lowerUnit upperUnit) target₀ ∧
      ContinuousAt
        (division.recoveredUpperTransverse lowerUnit upperUnit) target₀ ∧
      division.recoveredLowerPrimary lowerUnit target₀ =
        lowerRegularized target₀ ∧
      division.recoveredUpperPrimary upperUnit target₀ =
        upperRegularized target₀ ∧
      (∀ᶠ t in nhds target₀,
        deltaRho t = dRho t *
            (t.2.2 0 * division.recoveredLowerPrimary lowerUnit t +
              dSigma t * t.2.2 1 ^ 2 *
                division.recoveredLowerTransverse lowerUnit upperUnit t) ∧
          deltaSigma t = dSigma t *
            (t.2.2 1 * division.recoveredUpperPrimary upperUnit t +
              dRho t * t.2.2 0 ^ 2 *
                division.recoveredUpperTransverse lowerUnit upperUnit t)) := by
  obtain ⟨division⟩ := data.localColonDivision hamplitude₀ hnormal₀
  have hcontinuous := division.recoveredCoefficients_continuousAt
    hlowerUnit hupperUnit
  have hproducts := data.principal_products_of_punctured
    hamplitude₀ hnormal₀ hlowerUnit hupperUnit
      hlowerRegularized hupperRegularized hpunctured
  have hbase := division.recoveredPrimary_base lowerUnit upperUnit
  refine ⟨division, hcontinuous.1, hcontinuous.2.1,
    hcontinuous.2.2.1, hcontinuous.2.2.2,
    hbase.1.trans hproducts.1, hbase.2.trans hproducts.2, ?_⟩
  exact division.eventually_recoveredGapColon
    hlowerRecovery hupperRecovery

/-! ## Compact-uniform persistence of primary coefficients -/

/-- Two primary coefficient functions which agree with their nominal values
on the zero section stay within prescribed positive half-rates on one
uniform tube over a compact base.  This is the compactness/continuity step
needed after the endpoint product identities from the signed-principal
analysis have been exposed as zero-section identities. -/
theorem exists_uniform_primary_closeness_radius_of_compact_zeroSection
    {B E : Type*} [PseudoMetricSpace B]
    [NormedAddCommGroup E] [ProperSpace E]
    {K : Set B} (hK : IsCompact K) {radius : ℝ} (hradius : 0 < radius)
    (lowerPrimary upperPrimary : B × E → ℝ)
    (lowerNominal upperNominal : B → ℝ)
    (hlowerContinuous : ContinuousOn lowerPrimary
      (K ×ˢ Metric.closedBall (0 : E) radius))
    (hupperContinuous : ContinuousOn upperPrimary
      (K ×ˢ Metric.closedBall (0 : E) radius))
    (hlowerZero : ∀ b ∈ K, lowerPrimary (b, 0) = lowerNominal b)
    (hupperZero : ∀ b ∈ K, upperPrimary (b, 0) = upperNominal b)
    {lowerRate upperRate : ℝ}
    (hlowerRate : 0 < lowerRate) (hupperRate : 0 < upperRate) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ radius ∧
      ∀ b ∈ K, ∀ z : E, ‖z‖ < delta →
        |lowerPrimary (b, z) - lowerNominal b| ≤ lowerRate / 2 ∧
          |upperPrimary (b, z) - upperNominal b| ≤ upperRate / 2 := by
  let tube := K ×ˢ Metric.closedBall (0 : E) radius
  have htube : IsCompact tube :=
    isCompact_prod_closedBall hK (0 : E) radius
  have hlowerUC : UniformContinuousOn lowerPrimary tube :=
    htube.uniformContinuousOn_of_continuous hlowerContinuous
  have hupperUC : UniformContinuousOn upperPrimary tube :=
    htube.uniformContinuousOn_of_continuous hupperContinuous
  obtain ⟨deltaLower, hdeltaLower, hlowerClose⟩ :=
    Metric.uniformContinuousOn_iff.mp hlowerUC
      (lowerRate / 2) (div_pos hlowerRate (by norm_num))
  obtain ⟨deltaUpper, hdeltaUpper, hupperClose⟩ :=
    Metric.uniformContinuousOn_iff.mp hupperUC
      (upperRate / 2) (div_pos hupperRate (by norm_num))
  let delta := min radius (min deltaLower deltaUpper)
  have hdelta : 0 < delta :=
    lt_min hradius (lt_min hdeltaLower hdeltaUpper)
  refine ⟨delta, hdelta, min_le_left _ _, ?_⟩
  intro b hb z hz
  have hzRadius : ‖z‖ ≤ radius :=
    (le_of_lt hz).trans (min_le_left radius (min deltaLower deltaUpper))
  have hzTube : (b, z) ∈ tube := by
    refine ⟨hb, ?_⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hzRadius
  have hzeroTube : (b, (0 : E)) ∈ tube := by
    refine ⟨hb, ?_⟩
    simp [Metric.mem_closedBall, hradius.le]
  have hdistLower : dist (b, z) (b, (0 : E)) < deltaLower := by
    rw [dist_prod_same_left]
    simpa [dist_eq_norm] using hz.trans_le
      ((min_le_right radius (min deltaLower deltaUpper)).trans
        (min_le_left deltaLower deltaUpper))
  have hdistUpper : dist (b, z) (b, (0 : E)) < deltaUpper := by
    rw [dist_prod_same_left]
    simpa [dist_eq_norm] using hz.trans_le
      ((min_le_right radius (min deltaLower deltaUpper)).trans
        (min_le_right deltaLower deltaUpper))
  have hlower := hlowerClose (b, z) hzTube (b, 0) hzeroTube hdistLower
  have hupper := hupperClose (b, z) hzTube (b, 0) hzeroTube hdistUpper
  constructor
  · simpa [Real.dist_eq, hlowerZero b hb] using hlower.le
  · simpa [Real.dist_eq, hupperZero b hb] using hupper.le

namespace SixNodePseudoOrbitFactorSequenceData

/-- Complete compact-tube construction of `UniformCoefficientBounds` for
the scalar colon presentation.  Continuity and exact zero-section values
produce one radius on which both primary half-rate estimates hold, while
ordinary compactness bounds both transverse functions. -/
theorem exists_radius_scalarColonUniformCoefficientBounds_of_compact_zeroSection
    {B E : Type*} [PseudoMetricSpace B]
    [NormedAddCommGroup E] [ProperSpace E]
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (lowerPrimaryCoeff upperPrimaryCoeff
      lowerTransverseCoeff upperTransverseCoeff : ℕ → ℝ)
    {K : Set B} (hK : IsCompact K) {radius : ℝ}
    (hradius : 0 < radius)
    (basePoint : ℕ → B) (hbasePoint : ∀ n, basePoint n ∈ K)
    (tangent : ℕ → E)
    (lowerPrimaryTube upperPrimaryTube
      lowerTransverseTube upperTransverseTube : B × E → ℝ)
    (lowerNominal upperNominal : B → ℝ)
    (hlowerPrimaryContinuous : ContinuousOn lowerPrimaryTube
      (K ×ˢ Metric.closedBall (0 : E) radius))
    (hupperPrimaryContinuous : ContinuousOn upperPrimaryTube
      (K ×ˢ Metric.closedBall (0 : E) radius))
    (hlowerTransverseContinuous : ContinuousOn lowerTransverseTube
      (K ×ˢ Metric.closedBall (0 : E) radius))
    (hupperTransverseContinuous : ContinuousOn upperTransverseTube
      (K ×ˢ Metric.closedBall (0 : E) radius))
    (hlowerZero : ∀ b ∈ K,
      lowerPrimaryTube (b, 0) = lowerNominal b)
    (hupperZero : ∀ b ∈ K,
      upperPrimaryTube (b, 0) = upperNominal b)
    (hlowerPrimaryIdentify : ∀ n,
      lowerPrimaryCoeff n = lowerPrimaryTube (basePoint n, tangent n))
    (hupperPrimaryIdentify : ∀ n,
      upperPrimaryCoeff n = upperPrimaryTube (basePoint n, tangent n))
    (hlowerTransverseIdentify : ∀ n,
      lowerTransverseCoeff n =
        lowerTransverseTube (basePoint n, tangent n))
    (hupperTransverseIdentify : ∀ n,
      upperTransverseCoeff n =
        upperTransverseTube (basePoint n, tangent n))
    (hlowerNominalIdentify : ∀ n,
      sixNodeLowerRootPrincipalCoefficient lam
          (base n : Fin 6 → ℝ) (rho n) (sigma n) =
        lowerNominal (basePoint n))
    (hupperNominalIdentify : ∀ n,
      sixNodeUpperRootPrincipalCoefficient lam
          (base n : Fin 6 → ℝ) (rho n) (sigma n) =
        upperNominal (basePoint n)) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ radius ∧
      ((∀ n, ‖tangent n‖ < delta) →
        JointSignedFacePolynomialPresentation.UniformCoefficientBounds
          data base
          (scalarColonPolynomialPresentation
            lowerPrimaryCoeff upperPrimaryCoeff
              lowerTransverseCoeff upperTransverseCoeff)
          (scalarColonPromotedFactors
            lowerPrimaryCoeff upperPrimaryCoeff
              lowerTransverseCoeff upperTransverseCoeff)) := by
  obtain ⟨delta, hdelta, hdeltaRadius, hprimaryClose⟩ :=
    exists_uniform_primary_closeness_radius_of_compact_zeroSection
      hK hradius lowerPrimaryTube upperPrimaryTube
      lowerNominal upperNominal hlowerPrimaryContinuous
      hupperPrimaryContinuous hlowerZero hupperZero
      (sixNodeLowerRootPrincipalRate_pos hord)
      (sixNodeUpperRootPrincipalRate_pos hord)
  refine ⟨delta, hdelta, hdeltaRadius, ?_⟩
  intro hsmall
  let tube : Set (B × E) := K ×ˢ Metric.closedBall (0 : E) radius
  let point : ℕ → B × E := fun n ↦ (basePoint n, tangent n)
  have htube : IsCompact tube :=
    isCompact_prod_closedBall hK (0 : E) radius
  have hpoint : ∀ n, point n ∈ tube := by
    intro n
    refine ⟨hbasePoint n, ?_⟩
    have hzRadius : ‖tangent n‖ ≤ radius :=
      (le_of_lt (hsmall n)).trans hdeltaRadius
    simpa [Metric.mem_closedBall, dist_eq_norm] using hzRadius
  have hlowerClose : ∀ n,
      |lowerPrimaryCoeff n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeLowerRootPrincipalRate lam / 2 := by
    intro n
    have h := (hprimaryClose (basePoint n) (hbasePoint n)
      (tangent n) (hsmall n)).1
    rwa [← hlowerPrimaryIdentify n, ← hlowerNominalIdentify n] at h
  have hupperClose : ∀ n,
      |upperPrimaryCoeff n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeUpperRootPrincipalRate lam / 2 := by
    intro n
    have h := (hprimaryClose (basePoint n) (hbasePoint n)
      (tangent n) (hsmall n)).2
    rwa [← hupperPrimaryIdentify n, ← hupperNominalIdentify n] at h
  apply scalarColonUniformCoefficientBounds_of_compact_transverse
    data base lowerPrimaryCoeff upperPrimaryCoeff
      lowerTransverseCoeff upperTransverseCoeff
      htube point hpoint lowerTransverseTube upperTransverseTube
      hlowerTransverseContinuous hupperTransverseContinuous
  · intro n
    exact hlowerTransverseIdentify n
  · intro n
    exact hupperTransverseIdentify n
  · exact hlowerClose
  · exact hupperClose

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
