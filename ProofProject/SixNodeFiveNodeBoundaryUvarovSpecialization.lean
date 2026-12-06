module

public import ProofProject.SixNodeFiveNodeZeroDeletion
public import ProofProject.FiveNodeExternalFiniteMassSmoothBarrier
public import ProofProject.SixNodeExternalMovingRootBoundaryDerivative

@[expose] public section


/-!
# Boundary Uvarov specialization on a six-node support face

The zero-deletion identities identify the whole finite-external returned
core, not merely its first jet. Applying the adjacent five-node regular
normal therefore gives a scalar function whose external partial is exactly
the checked five-node Uvarov conormal coefficient. This is the Uvarov half
of the incidence, with no positivity assumption on the deleted
sixth weight.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Pull the adjacent five-node regular conormal back to the six-node finite-external returned chart on the face opposite `alpha`. -/
def sixNodeExternalReturnedFaceConormal
    (alpha : Fin 6) (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (E : κ → ℝ) : ℝ :=
  fiveNodeCanonicalRegularNormal (sixNodeFaceSpectrum alpha lam)
    (sixNodeFaceRestriction alpha
      (sixNodeExternalReturnedCoreChart lam eta w E))

/-- Exact function-level specialization: after deleting the persistent zero
coordinate, the six-node face conormal is the five-node rescaled
returned regular normal. -/
theorem sixNodeExternalReturnedFaceConormal_eq_fiveNode
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) {alpha : Fin 6}
    (hzero : w alpha = 0) :
    sixNodeExternalReturnedFaceConormal alpha lam eta w =
      fiveNodeExternalReturnedRescaledRegularNormal
        (sixNodeFaceSpectrum alpha lam) eta
        (sixNodeFaceRestriction alpha w)
        (threeStepWeightEnergy lam w) := by
  funext E
  unfold sixNodeExternalReturnedFaceConormal
    fiveNodeExternalReturnedRescaledRegularNormal
  congr 1
  funext i
  exact sixNodeExternalReturnedCoreChart_face_eq_fiveNodeRescaled
    eta E hzero i

/-- The external partial of the pulled-back face conormal is the actual
five-node Uvarov coefficient.  All hypotheses concern the five retained
coordinates; the deleted six-node coordinate is allowed to vanish. -/
theorem fderiv_sixNodeExternalReturnedFaceConormal_zero_apply_single
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (k : κ) {alpha : Fin 6}
    (hzero : w alpha = 0)
    (hlam : Function.Injective lam)
    (hfacePos : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hdetQ :
      (finiteMomentGram 3 (sixNodeFaceSpectrum alpha lam)
        (threeStepUnnormalizedNextWeight
          (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w))).det ≠ 0)
    (heval : ∀ i : Fin 5,
      (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)).eval
          (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hsum :
      ∑ i : Fin 5,
        fiveNodeNodalWeight (sixNodeFaceSpectrum alpha lam) i /
          (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w)).eval
              (sixNodeFaceSpectrum alpha lam i) = 0)
    (hproduct : ∀ i : Fin 5,
      (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)).eval
            (sixNodeFaceSpectrum alpha lam i) *
        (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (threeStepUnnormalizedNextWeight
            (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w))).eval
              (sixNodeFaceSpectrum alpha lam i) =
        threeStepWeightEnergy lam w)
    (hregularZero : FiveNodeExternalReturnedJointRegular
      (sixNodeFaceSpectrum alpha lam) eta
      (threeStepWeightEnergy lam w)
      (sixNodeFaceRestriction alpha w, 0)) :
    (fderiv ℝ
      (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
        (Pi.single k 1) =
      fiveNodeActualExternalReturnedNormalCoefficient
        (sixNodeFaceSpectrum alpha lam) eta
        (sixNodeFaceRestriction alpha w)
        (threeStepWeightEnergy lam w) k := by
  rw [sixNodeExternalReturnedFaceConormal_eq_fiveNode eta hzero]
  let lam5 := sixNodeFaceSpectrum alpha lam
  let w5 := sixNodeFaceRestriction alpha w
  let H := threeStepWeightEnergy lam w
  have hfixed :=
    fderiv_fiveNodeExternalReturnedRescaledRegularNormalJoint_apply_external_eq_fixed
      lam5 eta H w5 0 hregularZero k
  have hcoefficient :=
    fderiv_fiveNodeExternalReturnedRescaledRegularNormalJoint_zero_apply_external
      eta H k (sixNodeFaceSpectrum_injective hlam alpha) hfacePos hH
        hdetQ heval hsum hproduct hregularZero
  calc
    (fderiv ℝ
      (fiveNodeExternalReturnedRescaledRegularNormal lam5 eta w5 H) 0)
        (Pi.single k 1) =
      (fderiv ℝ
        (fiveNodeExternalReturnedRescaledRegularNormalJoint lam5 eta H)
          (w5, 0)) (fiveNodeExternalJointDirection k) := hfixed.symm
    _ = fiveNodeActualExternalReturnedNormalCoefficient
        lam5 eta w5 H k := hcoefficient

/-! ## The one remaining geometric incidence -/

/-- The precise pointwise conormal incidence needed from the
six-to-five coordinate change. It says that the differential of
the pulled-back five-node moment normal is the scale times the
six-node lower moving-root differential. -/
def SixNodeFiveNodeLowerMovingConormalIncidenceAt
    (alpha : Fin 6) (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (rho : ℝ) (k : κ) : Prop :=
  (fderiv ℝ
      (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
        (Pi.single k 1) =
    (fiveNodeMomentCurvature
          (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w) rho *
        (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum alpha lam)).eval rho /
        threeStepWeightEnergy lam w) *
      (fderiv ℝ
        (sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
          ((w, rho), 0)) (sixNodeExternalJointDirection k)

/-- Reflected upper-root incidence. -/
def SixNodeFiveNodeUpperMovingConormalIncidenceAt
    (alpha : Fin 6) (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (sigma : ℝ) (k : κ) : Prop :=
  (fderiv ℝ
      (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
        (Pi.single k 1) =
    (fiveNodeMomentCurvature
          (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w) sigma *
        (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum alpha lam)).eval sigma /
        threeStepWeightEnergy lam w) *
      (fderiv ℝ
        (sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
          ((w, sigma), 0)) (sixNodeExternalJointDirection k)

/-- Reduced to its fixed-endpoint differential. The moving-root
term disappears by the boundary-safe chain rule; all face base identities
are derived from the retained product and the displayed recovered root
pair. -/
theorem sixNodeFiveNodeLowerMovingConormalIncidenceAt_of_fixedEndpoint
    {alpha : Fin 6} {lam w : Fin 6 → ℝ} (eta : κ → ℝ)
    {rho sigma : ℝ} (k : κ)
    (hlam : Function.Injective lam)
    (hzero : w alpha = 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hproduct : ∀ i : Fin 5,
      (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)).eval
            (sixNodeFaceSpectrum alpha lam i) *
        (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (threeStepUnnormalizedNextWeight
            (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w))).eval
              (sixNodeFaceSpectrum alpha lam i) =
        threeStepWeightEnergy lam w)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, rho), 0))
    (hfixedEndpoint :
      (fderiv ℝ
          (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
            (Pi.single k 1) =
        (fiveNodeMomentCurvature
              (sixNodeFaceSpectrum alpha lam)
              (sixNodeFaceRestriction alpha w) rho *
            (Lagrange.nodal Finset.univ
              (sixNodeFaceSpectrum alpha lam)).eval rho /
            threeStepWeightEnergy lam w) *
          (fderiv ℝ
            (sixNodeExternalReturnedNormalJointEval lam eta)
              ((w, rho), 0)) (sixNodeExternalJointDirection k)) :
    SixNodeFiveNodeLowerMovingConormalIncidenceAt
      alpha lam eta w rho k := by
  have hcore := sixNodeExternalReturnedCoreJointChart_zero_of_faceProduct
    eta rho hzero hH hproduct
  have hroot :=
    sixNodeExternalReturnedLowerRootJoint_zero_of_core_and_rootPair
      eta hcore hK hrs
  have hnormal :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair
      hfixed hK
  have hmove :=
    fderiv_sixNodeExternalReturnedMovingLowerNormalJoint_eq_fixed_of_base
      eta k hlam hregular hcore hroot hnormal
  unfold SixNodeFiveNodeLowerMovingConormalIncidenceAt
  rw [hmove]
  exact hfixedEndpoint

/-- Reflected upper endpoint reduction. -/
theorem sixNodeFiveNodeUpperMovingConormalIncidenceAt_of_fixedEndpoint
    {alpha : Fin 6} {lam w : Fin 6 → ℝ} (eta : κ → ℝ)
    {rho sigma : ℝ} (k : κ)
    (hlam : Function.Injective lam)
    (hzero : w alpha = 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hproduct : ∀ i : Fin 5,
      (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)).eval
            (sixNodeFaceSpectrum alpha lam i) *
        (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (threeStepUnnormalizedNextWeight
            (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w))).eval
              (sixNodeFaceSpectrum alpha lam i) =
        threeStepWeightEnergy lam w)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, sigma), 0))
    (hfixedEndpoint :
      (fderiv ℝ
          (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
            (Pi.single k 1) =
        (fiveNodeMomentCurvature
              (sixNodeFaceSpectrum alpha lam)
              (sixNodeFaceRestriction alpha w) sigma *
            (Lagrange.nodal Finset.univ
              (sixNodeFaceSpectrum alpha lam)).eval sigma /
            threeStepWeightEnergy lam w) *
          (fderiv ℝ
            (sixNodeExternalReturnedNormalJointEval lam eta)
              ((w, sigma), 0)) (sixNodeExternalJointDirection k)) :
    SixNodeFiveNodeUpperMovingConormalIncidenceAt
      alpha lam eta w sigma k := by
  have hcore := sixNodeExternalReturnedCoreJointChart_zero_of_faceProduct
    eta sigma hzero hH hproduct
  have hroot :=
    sixNodeExternalReturnedUpperRootJoint_zero_of_core_and_rootPair
      eta hcore hK hrs
  have hnormal :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair
      hfixed hK
  have hmove :=
    fderiv_sixNodeExternalReturnedMovingUpperNormalJoint_eq_fixed_of_base
      eta k hlam hregular hcore hroot hnormal
  unfold SixNodeFiveNodeUpperMovingConormalIncidenceAt
  rw [hmove]
  exact hfixedEndpoint

/-- Once the exact coordinate incidence is supplied, nonvanishing of the
five-node endpoint conormal transfers to strict nonvanishing of the six-node lower moving derivative. -/
theorem sixNodeLowerMovingDerivative_abs_pos_of_faceConormal
    {alpha : Fin 6} {lam w : Fin 6 → ℝ} {eta : κ → ℝ}
    {rho : ℝ} {k : κ}
    (hface : 0 < |(fderiv ℝ
      (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
        (Pi.single k 1)|)
    (hincidence : SixNodeFiveNodeLowerMovingConormalIncidenceAt
      alpha lam eta w rho k) :
    0 < |(fderiv ℝ
      (sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
        ((w, rho), 0)) (sixNodeExternalJointDirection k)| := by
  apply abs_pos_of_incident_conormal_lower_bound
    (L := |(fderiv ℝ
      (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
        (Pi.single k 1)|) hface le_rfl
  exact hincidence

/-- Reflected upper transfer. -/
theorem sixNodeUpperMovingDerivative_abs_pos_of_faceConormal
    {alpha : Fin 6} {lam w : Fin 6 → ℝ} {eta : κ → ℝ}
    {sigma : ℝ} {k : κ}
    (hface : 0 < |(fderiv ℝ
      (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
        (Pi.single k 1)|)
    (hincidence : SixNodeFiveNodeUpperMovingConormalIncidenceAt
      alpha lam eta w sigma k) :
    0 < |(fderiv ℝ
      (sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
        ((w, sigma), 0)) (sixNodeExternalJointDirection k)| := by
  apply abs_pos_of_incident_conormal_lower_bound
    (L := |(fderiv ℝ
      (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
        (Pi.single k 1)|) hface le_rfl
  exact hincidence

end

end ProofProject
