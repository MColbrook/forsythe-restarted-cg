module

public import ProofProject.SixNodeOrbitJointTubeChart
public import ProofProject.SixNodeCompletionCurrentReturnRootNormalForm
public import ProofProject.SixNodeOneFaceRootIncrement

@[expose] public section


/-!
# Signed-face control in a completion joint chart

This file connects the endpoint/collision-safe polynomial division to the
actual current-to-return roots of an independently chosen completion block.
The joint chart is used only to reconstruct the phase-zero weight;
the signed-face polynomial presentation and its compact coefficient bounds
are retained explicitly.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators

set_option maxHeartbeats 2000000

namespace SixNodePseudoOrbitFactorSequenceData

/-- At the actual root-normal coordinate, the returned lower root computed
in any joint chart is the labelled phase-two lower root. -/
theorem jointActualReturnedLowerRoot_eq_return
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam w base)
    (joint : SixNodeOrbitJointChartData hord.injective hSum base center)
    (n : ℕ) :
    sixNodeJointActualReturnedLowerRoot hord.injective
        (base n) (center n) (rho n) (sigma n)
        ![data.lowerIncomingNormal n, data.upperIncomingNormal n] =
      rhoReturn n := by
  have hreconstruct := data.reconstruct_of_joint
    hord hSum base center baseData joint n
  have hfactor := data.explicitRecoveredQuadratic_return_factorization
    hord.injective n
  unfold sixNodeJointActualReturnedLowerRoot
  unfold sixNodeJointActualReturnedQuadraticCoefficients
  rw [hreconstruct]
  apply sixNodeLowerRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam (w n))).coeff 0 = _
    rw [hfactor]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  · change (sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam (w n))).coeff 1 = _
    rw [hfactor]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _
  · exact (data.rootReturn n).2.1.2.trans
      (hord.2.2.1.trans (data.rootReturn n).2.2.1)

/-- Upper-root analogue of `jointActualReturnedLowerRoot_eq_return`. -/
theorem jointActualReturnedUpperRoot_eq_return
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam w base)
    (joint : SixNodeOrbitJointChartData hord.injective hSum base center)
    (n : ℕ) :
    sixNodeJointActualReturnedUpperRoot hord.injective
        (base n) (center n) (rho n) (sigma n)
        ![data.lowerIncomingNormal n, data.upperIncomingNormal n] =
      sigmaReturn n := by
  have hreconstruct := data.reconstruct_of_joint
    hord hSum base center baseData joint n
  have hfactor := data.explicitRecoveredQuadratic_return_factorization
    hord.injective n
  unfold sixNodeJointActualReturnedUpperRoot
  unfold sixNodeJointActualReturnedQuadraticCoefficients
  rw [hreconstruct]
  apply sixNodeUpperRootOfCoefficients_eq
  · change (sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam (w n))).coeff 0 = _
    rw [hfactor]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  · change (sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightReturn lam (w n))).coeff 1 = _
    rw [hfactor]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _
  · exact (data.rootReturn n).2.1.2.trans
      (hord.2.2.1.trans (data.rootReturn n).2.2.1)

/-! ## Polynomial signed-face presentation -/

/-- A polynomial presentation of the two actual joint-chart root
increments in the four variables

`(outer endpoint gap, opposite endpoint gap, primary normal, opposite normal)`.

For the upper root the roles of lower and upper are exchanged.  The three
algebraic hypotheses per root are precisely the hypotheses of
`sixNode_oneFaceRootIncrement_promotion`; in particular, common-factor
collision promotion is performed by that checked theorem and is not hidden
in a continuity argument. -/
structure JointSignedFacePolynomialPresentation where
  lowerF : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  lowerG : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  lowerL : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  lowerA₂ : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  lowerB₂ : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  lowerC₂ : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  upperF : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  upperG : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  upperL : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  upperA₂ : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  upperB₂ : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  upperC₂ : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  lower_outer : ∀ n, lowerF n =
    sixNodeOneFaceOuterEndpointVar * lowerG n
  lower_jet : ∀ n, lowerG n =
    sixNodeCollisionPrimaryVar * lowerL n +
      sixNodeCollisionPrimaryVar ^ 2 * lowerA₂ n +
      sixNodeCollisionPrimaryVar * sixNodeCollisionSecondaryVar * lowerB₂ n +
      sixNodeCollisionSecondaryVar ^ 2 * lowerC₂ n
  lower_opposite_face : ∀ n, sixNodeCollisionFace (lowerG n) = 0
  upper_outer : ∀ n, upperF n =
    sixNodeOneFaceOuterEndpointVar * upperG n
  upper_jet : ∀ n, upperG n =
    sixNodeCollisionPrimaryVar * upperL n +
      sixNodeCollisionPrimaryVar ^ 2 * upperA₂ n +
      sixNodeCollisionPrimaryVar * sixNodeCollisionSecondaryVar * upperB₂ n +
      sixNodeCollisionSecondaryVar ^ 2 * upperC₂ n
  upper_opposite_face : ∀ n, sixNodeCollisionFace (upperG n) = 0

/-- Identification of an algebraic signed-face presentation with the two
joint-chart root increments of a completion factor sequence. -/
structure JointSignedFacePolynomialRealization
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (presentation : JointSignedFacePolynomialPresentation) : Prop where
  lower_eval : ∀ n,
    sixNodeOneFaceRootIncrementEval (presentation.lowerF n)
        (sixNodeLowerRootGapWeight lam (rho n))
        (sixNodeUpperRootGapWeight lam (sigma n))
        (data.lowerIncomingNormal n) (data.upperIncomingNormal n) =
      sixNodeJointActualReturnedLowerRoot hord.injective
          (base n) (center n) (rho n) (sigma n)
          ![data.lowerIncomingNormal n, data.upperIncomingNormal n] - rho n
  upper_eval : ∀ n,
    sixNodeOneFaceRootIncrementEval (presentation.upperF n)
        (sixNodeUpperRootGapWeight lam (sigma n))
        (sixNodeLowerRootGapWeight lam (rho n))
        (data.upperIncomingNormal n) (data.lowerIncomingNormal n) =
      sixNodeJointActualReturnedUpperRoot hord.injective
          (base n) (center n) (rho n) (sigma n)
          ![data.lowerIncomingNormal n, data.upperIncomingNormal n] - sigma n

namespace JointSignedFacePolynomialPresentation

/-- The promoted factors supplied by exact endpoint division and collision
promotion.  They are stored as data so later compact bounds do not rely on
continuity of a pointwise `Classical.choose`. -/
structure PromotedFactors
    (presentation : JointSignedFacePolynomialPresentation) where
  lowerR : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  lowerQ : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  upperR : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  upperQ : ℕ → SixNodeOneFaceRootIncrementPolynomial ℝ
  lower_factor : ∀ n, presentation.lowerF n =
    sixNodeOneFaceOuterEndpointVar *
      (sixNodeCollisionPrimaryVar * lowerR n +
        sixNodeCollisionEndpointVar *
          sixNodeCollisionSecondaryVar ^ 2 * lowerQ n)
  lower_origin : ∀ n, sixNodeCollisionOrigin (lowerR n) =
    sixNodeCollisionOrigin (presentation.lowerL n)
  upper_factor : ∀ n, presentation.upperF n =
    sixNodeOneFaceOuterEndpointVar *
      (sixNodeCollisionPrimaryVar * upperR n +
        sixNodeCollisionEndpointVar *
          sixNodeCollisionSecondaryVar ^ 2 * upperQ n)
  upper_origin : ∀ n, sixNodeCollisionOrigin (upperR n) =
    sixNodeCollisionOrigin (presentation.upperL n)

/-- Exact polynomial endpoint division and collision promotion, performed
simultaneously for all completion blocks. -/
theorem nonempty_promotedFactors
    (presentation : JointSignedFacePolynomialPresentation) :
    Nonempty (PromotedFactors presentation) := by
  have hlower (n : ℕ) : ∃ R q : SixNodeOneFaceRootIncrementPolynomial ℝ,
      presentation.lowerF n = sixNodeOneFaceOuterEndpointVar *
        (sixNodeCollisionPrimaryVar * R +
          sixNodeCollisionEndpointVar *
            sixNodeCollisionSecondaryVar ^ 2 * q) ∧
      sixNodeCollisionOrigin R =
        sixNodeCollisionOrigin (presentation.lowerL n) :=
    sixNode_oneFaceRootIncrement_promotion
      (presentation.lowerF n) (presentation.lowerG n)
      (presentation.lowerL n) (presentation.lowerA₂ n)
      (presentation.lowerB₂ n) (presentation.lowerC₂ n)
      (presentation.lower_outer n) (presentation.lower_jet n)
      (presentation.lower_opposite_face n)
  have hupper (n : ℕ) : ∃ R q : SixNodeOneFaceRootIncrementPolynomial ℝ,
      presentation.upperF n = sixNodeOneFaceOuterEndpointVar *
        (sixNodeCollisionPrimaryVar * R +
          sixNodeCollisionEndpointVar *
            sixNodeCollisionSecondaryVar ^ 2 * q) ∧
      sixNodeCollisionOrigin R =
        sixNodeCollisionOrigin (presentation.upperL n) :=
    sixNode_oneFaceRootIncrement_promotion
      (presentation.upperF n) (presentation.upperG n)
      (presentation.upperL n) (presentation.upperA₂ n)
      (presentation.upperB₂ n) (presentation.upperC₂ n)
      (presentation.upper_outer n) (presentation.upper_jet n)
      (presentation.upper_opposite_face n)
  choose lowerR lowerQ hlowerFactor hlowerOrigin using hlower
  choose upperR upperQ hupperFactor hupperOrigin using hupper
  exact ⟨{
    lowerR := lowerR
    lowerQ := lowerQ
    upperR := upperR
    upperQ := upperQ
    lower_factor := hlowerFactor
    lower_origin := hlowerOrigin
    upper_factor := hupperFactor
    upper_origin := hupperOrigin }⟩

/-- Evaluation of the promoted lower primary coefficient at one completion
block.  Naming this scalar keeps the compact-bound interface small. -/
noncomputable def lowerPrimaryEval
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {presentation : JointSignedFacePolynomialPresentation}
    (promoted : PromotedFactors presentation) (n : ℕ) : ℝ :=
  sixNodeOneFaceRootIncrementEval (promoted.lowerR n)
    (sixNodeLowerRootGapWeight lam (rho n))
    (sixNodeUpperRootGapWeight lam (sigma n))
    (data.lowerIncomingNormal n) (data.upperIncomingNormal n)

/-- Evaluation of the promoted upper primary coefficient. -/
noncomputable def upperPrimaryEval
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {presentation : JointSignedFacePolynomialPresentation}
    (promoted : PromotedFactors presentation) (n : ℕ) : ℝ :=
  sixNodeOneFaceRootIncrementEval (promoted.upperR n)
    (sixNodeUpperRootGapWeight lam (sigma n))
    (sixNodeLowerRootGapWeight lam (rho n))
    (data.upperIncomingNormal n) (data.lowerIncomingNormal n)

/-- Evaluation of the promoted lower transverse coefficient. -/
noncomputable def lowerTransverseEval
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {presentation : JointSignedFacePolynomialPresentation}
    (promoted : PromotedFactors presentation) (n : ℕ) : ℝ :=
  sixNodeOneFaceRootIncrementEval (promoted.lowerQ n)
    (sixNodeLowerRootGapWeight lam (rho n))
    (sixNodeUpperRootGapWeight lam (sigma n))
    (data.lowerIncomingNormal n) (data.upperIncomingNormal n)

/-- Evaluation of the promoted upper transverse coefficient. -/
noncomputable def upperTransverseEval
    {lam : Fin 6 → ℝ} {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {presentation : JointSignedFacePolynomialPresentation}
    (promoted : PromotedFactors presentation) (n : ℕ) : ℝ :=
  sixNodeOneFaceRootIncrementEval (promoted.upperQ n)
    (sixNodeUpperRootGapWeight lam (sigma n))
    (sixNodeLowerRootGapWeight lam (rho n))
    (data.upperIncomingNormal n) (data.lowerIncomingNormal n)

/-- The compact coefficient bounds which remain after exact endpoint and
collision division.  They are stated only for the selected promoted
polynomials at the actual completion points; in particular, no continuity
of `Classical.choose` is assumed. -/
def UniformCoefficientBounds
    {lam : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (presentation : JointSignedFacePolynomialPresentation)
    (promoted : PromotedFactors presentation) : Prop :=
  ∃ crossBound : ℝ, 0 ≤ crossBound ∧
    (∀ n, |lowerTransverseEval data promoted n| ≤ crossBound) ∧
    (∀ n, |upperTransverseEval data promoted n| ≤ crossBound) ∧
    (∀ n,
      |lowerPrimaryEval data promoted n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeLowerRootPrincipalRate lam / 2) ∧
    ∀ n,
      |upperPrimaryEval data promoted n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeUpperRootPrincipalRate lam / 2

/-- The completion endpoint/collision theorem. A whole joint source
tube reconstructs the actual blocks. Exact polynomial face division and
collision promotion supply the two promoted coefficients, and a single
uniform compact bound on those coefficients gives precisely the
current-to-return boundary control required downstream.

The positivity of `epsilon` is retained because this is the interface
returned by the shifted source-tube constructor, although the algebraic
conclusion only uses source membership and smallness. -/
theorem nonempty_jointActualBoundaryCurrentReturnControl_of_sourceTube_and_signedFaceBounds
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (base center : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam w base)
    {epsilon : ℝ} (_hepsilon : 0 < epsilon)
    (hsource : ∀ n (z : SixNodeProbabilityTangent), ‖z‖ < epsilon →
      SixNodeJointChartSource hord.injective (center n)
        (base n : Fin 6 → ℝ) z)
    (hsmall : ∀ n,
      ‖SixNodeOrbitJointBaseData.tangent hSum base n‖ < epsilon)
    (presentation : JointSignedFacePolynomialPresentation)
    (realization : JointSignedFacePolynomialRealization
      hord data base center presentation)
    (promoted : PromotedFactors presentation)
    (bounds : UniformCoefficientBounds data base presentation promoted) :
    Nonempty (JointActualBoundaryCurrentReturnControl hord data base) := by
  let joint : SixNodeOrbitJointChartData
      hord.injective hSum base center :=
    sixNodeOrbitJointChartData_of_sourceTube hsource hsmall
  obtain ⟨crossBound, hcross, hLowerQ, hUpperQ,
      hLowerClose, hUpperClose⟩ := bounds
  let coefficientRho : ℕ → ℝ := fun n ↦
    lowerPrimaryEval data promoted n
  let coefficientSigma : ℕ → ℝ := fun n ↦
    upperPrimaryEval data promoted n
  refine ⟨⟨coefficientRho, coefficientSigma,
    ⟨crossBound, hcross, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro n
    exact hLowerClose n
  · intro n
    exact hUpperClose n
  · intro n
    have hdRho : 0 ≤ sixNodeLowerRootGapWeight lam (rho n) :=
      (sixNodeLowerRootGapWeight_pos (data.root0 n).2.1).le
    have hdSigma : 0 ≤ sixNodeUpperRootGapWeight lam (sigma n) :=
      (sixNodeUpperRootGapWeight_pos (data.root0 n).2.2).le
    have hq :
        |sixNodeOneFaceRootIncrementEval (promoted.lowerQ n)
          (sixNodeLowerRootGapWeight lam (rho n))
          (sixNodeUpperRootGapWeight lam (sigma n))
          (data.lowerIncomingNormal n)
          (data.upperIncomingNormal n)| ≤ crossBound := by
      simpa [lowerTransverseEval] using hLowerQ n
    have hrem := sixNode_oneFaceRootIncrement_remainder_bound
      (promoted.lower_factor n) hdRho hdSigma hq
    rw [realization.lower_eval n,
      data.jointActualReturnedLowerRoot_eq_return
        hord hSum base center baseData joint n] at hrem
    simpa [coefficientRho, lowerPrimaryEval] using hrem
  · intro n
    have hdSigma : 0 ≤ sixNodeUpperRootGapWeight lam (sigma n) :=
      (sixNodeUpperRootGapWeight_pos (data.root0 n).2.2).le
    have hdRho : 0 ≤ sixNodeLowerRootGapWeight lam (rho n) :=
      (sixNodeLowerRootGapWeight_pos (data.root0 n).2.1).le
    have hq :
        |sixNodeOneFaceRootIncrementEval (promoted.upperQ n)
          (sixNodeUpperRootGapWeight lam (sigma n))
          (sixNodeLowerRootGapWeight lam (rho n))
          (data.upperIncomingNormal n)
          (data.lowerIncomingNormal n)| ≤ crossBound := by
      simpa [upperTransverseEval] using hUpperQ n
    have hrem := sixNode_oneFaceRootIncrement_remainder_bound
      (promoted.upper_factor n) hdSigma hdRho hq
    rw [realization.upper_eval n,
      data.jointActualReturnedUpperRoot_eq_return
        hord hSum base center baseData joint n] at hrem
    simpa [coefficientSigma, upperPrimaryEval] using hrem

/-- Direct form of the signed-face/source-tube theorem. -/
theorem nonempty_uniformCurrentReturnRootNormalForm_of_sourceTube_and_signedFaceBounds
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
    (presentation : JointSignedFacePolynomialPresentation)
    (realization : JointSignedFacePolynomialRealization
      hord data base center presentation)
    (promoted : PromotedFactors presentation)
    (bounds : UniformCoefficientBounds data base presentation promoted) :
    Nonempty (UniformCurrentReturnRootNormalForm hord data) := by
  apply nonempty_uniformCurrentReturnRootNormalForm_of_jointControl
    hord data base
  exact nonempty_jointActualBoundaryCurrentReturnControl_of_sourceTube_and_signedFaceBounds
    hord data hSum base center baseData hepsilon hsource hsmall
      presentation realization promoted bounds

end JointSignedFacePolynomialPresentation

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
