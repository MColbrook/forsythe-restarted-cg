module

public import ProofProject.SixNodeOneFaceCoefficientRawSource
public import ProofProject.SixNodeFiveNodeSameFaceTransverseIncidence
public import ProofProject.SixNodeFiveNodeFaceRootIncrementEstimate

@[expose] public section


/-!
# Exact five-node coordinates on a one-face restriction

These identities concern the actual weight state.  They apply on either
side of a deleted node and do not assume coprimality.  Normalization uses
the positive ordered root gap, hence agrees with the sign-normalized
five-node transverse coordinate in both orientations.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 6000000

def sixNodeWeightLowerFaceCoefficientQ (lam w : Fin 6 → ℝ) : ℝ :=
  -(sixNodeExplicitFactorNormal lam w).eval
      (sixNodeLowerRootOfCoefficients (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) /
    (sixNodeUpperRootOfCoefficients (sixNodeExplicitRecoveredQuadraticCoefficients lam w) -
      sixNodeLowerRootOfCoefficients (sixNodeExplicitRecoveredQuadraticCoefficients lam w))

def sixNodeWeightUpperFaceCoefficientQ (lam w : Fin 6 → ℝ) : ℝ :=
  -(sixNodeExplicitFactorNormal lam w).eval
      (sixNodeUpperRootOfCoefficients (sixNodeExplicitRecoveredQuadraticCoefficients lam w)) /
    (sixNodeUpperRootOfCoefficients (sixNodeExplicitRecoveredQuadraticCoefficients lam w) -
      sixNodeLowerRootOfCoefficients (sixNodeExplicitRecoveredQuadraticCoefficients lam w))

theorem sixNodeWeightFaceCoefficient_face_roots_of_upperDeleted
    {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam) (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (horder : fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) < lam alpha) :
    sixNodeLowerRootOfCoefficients (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
        fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w) ∧
      sixNodeUpperRootOfCoefficients (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
        lam alpha := by
  have hK := sixNodeExplicitRecoveredQuadratic_eq_face_recoveryPivot_mul hlam hzero hw
  have h0 := congrArg (fun K : ℝ[X] ↦ K.coeff 0) hK
  have h1 := congrArg (fun K : ℝ[X] ↦ K.coeff 1) hK
  have hc0 : (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 0 =
      fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) * lam alpha := by
    simpa [sixNodeExplicitRecoveredQuadraticCoefficients] using h0
  have hc1 : (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 1 =
      -(fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) + lam alpha) := by
    simpa [sixNodeExplicitRecoveredQuadraticCoefficients] using h1
  exact ⟨sixNodeLowerRootOfCoefficients_eq hc0 hc1 horder,
    sixNodeUpperRootOfCoefficients_eq hc0 hc1 horder⟩

theorem sixNodeWeightFaceCoefficient_face_roots_of_lowerDeleted
    {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam) (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (horder : lam alpha < fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)) :
    sixNodeLowerRootOfCoefficients (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
        lam alpha ∧
      sixNodeUpperRootOfCoefficients (sixNodeExplicitRecoveredQuadraticCoefficients lam w) =
        fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w) := by
  have hK := sixNodeExplicitRecoveredQuadratic_eq_face_recoveryPivot_mul hlam hzero hw
  have h0 := congrArg (fun K : ℝ[X] ↦ K.coeff 0) hK
  have h1 := congrArg (fun K : ℝ[X] ↦ K.coeff 1) hK
  have hc0 : (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 0 =
      lam alpha * fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) := by
    simpa [sixNodeExplicitRecoveredQuadraticCoefficients, mul_comm] using h0
  have hc1 : (sixNodeExplicitRecoveredQuadraticCoefficients lam w) 1 =
      -(lam alpha + fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)) := by
    simpa [sixNodeExplicitRecoveredQuadraticCoefficients, add_comm] using h1
  exact ⟨sixNodeLowerRootOfCoefficients_eq hc0 hc1 horder,
    sixNodeUpperRootOfCoefficients_eq hc0 hc1 horder⟩

theorem sixNodeWeightUpperFaceCoefficientQ_face_eq_fiveNode
    {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam) (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (horder : fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) < lam alpha) :
    sixNodeWeightUpperFaceCoefficientQ lam w =
      fiveNodeContinuedTransverseQ (sixNodeFaceSpectrum alpha lam) (lam alpha)
        (sixNodeFaceRestriction alpha w) := by
  obtain ⟨hl, hu⟩ := sixNodeWeightFaceCoefficient_face_roots_of_upperDeleted hlam hzero hw horder
  unfold sixNodeWeightUpperFaceCoefficientQ
  rw [hl, hu, sixNodeExplicitFactorNormal_face_eval_deleted_eq_continued hlam hzero hw]
  unfold fiveNodeContinuedTransverseQ fiveNodeContinuedTransverseE
  rw [Real.sign_of_pos (sub_pos.mpr horder), one_mul]

theorem sixNodeWeightLowerFaceCoefficientQ_face_eq_fiveNode
    {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam) (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (horder : lam alpha < fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)) :
    sixNodeWeightLowerFaceCoefficientQ lam w =
      fiveNodeContinuedTransverseQ (sixNodeFaceSpectrum alpha lam) (lam alpha)
        (sixNodeFaceRestriction alpha w) := by
  obtain ⟨hl, hu⟩ := sixNodeWeightFaceCoefficient_face_roots_of_lowerDeleted hlam hzero hw horder
  unfold sixNodeWeightLowerFaceCoefficientQ
  rw [hl, hu, sixNodeExplicitFactorNormal_face_eval_deleted_eq_continued hlam hzero hw]
  unfold fiveNodeContinuedTransverseQ fiveNodeContinuedTransverseE
  rw [Real.sign_of_neg (sub_neg.mpr horder), neg_one_mul]
  rw [← neg_sub (lam alpha), div_neg]

/-- The coefficient implementation of the returned moving normal equals
the polynomial evaluation whenever the returned state is regular. -/
theorem sixNodeOneFaceCoefficientRawSources_eq_weight_return
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (p : SixNodeOneFaceWeightChartSpace alpha)
    (hdegree : (sixNodeExplicitFactorNormal lam
      (threeStepWeightReturn lam (sixNodeOneFaceWeight base alpha pivot p))).natDegree ≤ 1) :
    sixNodeOneFaceLowerFaceCoefficientRawSource lam base alpha pivot p =
        sixNodeWeightLowerFaceCoefficientQ lam
            (threeStepWeightReturn lam (sixNodeOneFaceWeight base alpha pivot p)) -
          sixNodeWeightLowerFaceCoefficientQ lam (sixNodeOneFaceWeight base alpha pivot p) ∧
      sixNodeOneFaceUpperFaceCoefficientRawSource lam base alpha pivot p =
        sixNodeWeightUpperFaceCoefficientQ lam
            (threeStepWeightReturn lam (sixNodeOneFaceWeight base alpha pivot p)) -
          sixNodeWeightUpperFaceCoefficientQ lam (sixNodeOneFaceWeight base alpha pivot p) := by
  constructor
  · unfold sixNodeOneFaceLowerFaceCoefficientRawSource sixNodeWeightLowerFaceCoefficientQ
      sixNodeOneFaceReturnedLowerMovingNormal sixNodeOneFaceCurrentLowerMovingNormal
      sixNodeActualWeightMovingLowerRootNormalReturn
    simp only [sixNodeExplicitFactorCoordinates, sixNodeAffineCoefficientEval_apply,
      sixNodeExplicitFactorNormalCoefficients, sixNodeOneFaceReturnedGap,
      sixNodeOneFaceCurrentGap, sixNodeOneFaceReturnedLowerRoot,
      sixNodeOneFaceReturnedUpperRoot, sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceCurrentUpperRoot, sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentQuadraticCoefficients]
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    norm_num only [Fin.val_zero, Fin.val_one]
    ring
  · unfold sixNodeOneFaceUpperFaceCoefficientRawSource sixNodeWeightUpperFaceCoefficientQ
      sixNodeOneFaceReturnedUpperMovingNormal sixNodeOneFaceCurrentUpperMovingNormal
      sixNodeActualWeightMovingUpperRootNormalReturn
    simp only [sixNodeExplicitFactorCoordinates, sixNodeAffineCoefficientEval_apply,
      sixNodeExplicitFactorNormalCoefficients, sixNodeOneFaceReturnedGap,
      sixNodeOneFaceCurrentGap, sixNodeOneFaceReturnedLowerRoot,
      sixNodeOneFaceReturnedUpperRoot, sixNodeOneFaceCurrentLowerRoot,
      sixNodeOneFaceCurrentUpperRoot, sixNodeOneFaceReturnedQuadraticCoefficients,
      sixNodeOneFaceCurrentQuadraticCoefficients]
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    norm_num only [Fin.val_zero, Fin.val_one]
    ring

/-- Exact upper-deleted face restriction of the normalized source. -/
theorem sixNodeOneFaceUpperFaceCoefficientRawSource_face_eq_fiveNodeIncrement
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (p : SixNodeOneFaceWeightChartSpace alpha)
    (hlam : Function.Injective lam)
    (hzero : sixNodeOneFaceWeight base alpha pivot p alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha
      (sixNodeOneFaceWeight base alpha pivot p) i)
    (hwr : ∀ i : Fin 5, 0 < threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p)) i)
    (horder : fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p)) < lam alpha)
    (horderReturn : fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p))) < lam alpha)
    (hdegree : (sixNodeExplicitFactorNormal lam
      (threeStepWeightReturn lam (sixNodeOneFaceWeight base alpha pivot p))).natDegree ≤ 1) :
    sixNodeOneFaceUpperFaceCoefficientRawSource lam base alpha pivot p =
      fiveNodeContinuedTransverseQ (sixNodeFaceSpectrum alpha lam) (lam alpha)
          (threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p))) -
        fiveNodeContinuedTransverseQ (sixNodeFaceSpectrum alpha lam) (lam alpha)
          (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p)) := by
  have hface : sixNodeFaceRestriction alpha
      (threeStepWeightReturn lam (sixNodeOneFaceWeight base alpha pivot p)) =
      threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p)) := by
    funext i
    exact threeStepWeightReturn_sixNode_face hzero i
  rw [(sixNodeOneFaceCoefficientRawSources_eq_weight_return p hdegree).2,
    sixNodeWeightUpperFaceCoefficientQ_face_eq_fiveNode hlam hzero hw horder,
    sixNodeWeightUpperFaceCoefficientQ_face_eq_fiveNode hlam
      (threeStepWeightReturn_sixNode_deleted hzero)
      (by simpa only [hface] using hwr)
      (by simpa only [hface] using horderReturn), hface]

/-- The same exact restriction in the reflected lower-deleted orientation. -/
theorem sixNodeOneFaceLowerFaceCoefficientRawSource_face_eq_fiveNodeIncrement
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (p : SixNodeOneFaceWeightChartSpace alpha)
    (hlam : Function.Injective lam)
    (hzero : sixNodeOneFaceWeight base alpha pivot p alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha
      (sixNodeOneFaceWeight base alpha pivot p) i)
    (hwr : ∀ i : Fin 5, 0 < threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p)) i)
    (horder : lam alpha < fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p)))
    (horderReturn : lam alpha < fiveNodeCurrentRecoveryPivot (sixNodeFaceSpectrum alpha lam)
        (threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p))))
    (hdegree : (sixNodeExplicitFactorNormal lam
      (threeStepWeightReturn lam (sixNodeOneFaceWeight base alpha pivot p))).natDegree ≤ 1) :
    sixNodeOneFaceLowerFaceCoefficientRawSource lam base alpha pivot p =
      fiveNodeContinuedTransverseQ (sixNodeFaceSpectrum alpha lam) (lam alpha)
          (threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p))) -
        fiveNodeContinuedTransverseQ (sixNodeFaceSpectrum alpha lam) (lam alpha)
          (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p)) := by
  have hface : sixNodeFaceRestriction alpha
      (threeStepWeightReturn lam (sixNodeOneFaceWeight base alpha pivot p)) =
      threeStepWeightReturn (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha (sixNodeOneFaceWeight base alpha pivot p)) := by
    funext i
    exact threeStepWeightReturn_sixNode_face hzero i
  rw [(sixNodeOneFaceCoefficientRawSources_eq_weight_return p hdegree).1,
    sixNodeWeightLowerFaceCoefficientQ_face_eq_fiveNode hlam hzero hw horder,
    sixNodeWeightLowerFaceCoefficientQ_face_eq_fiveNode hlam
      (threeStepWeightReturn_sixNode_deleted hzero)
      (by simpa only [hface] using hwr)
      (by simpa only [hface] using horderReturn), hface]

end

end ProofProject
