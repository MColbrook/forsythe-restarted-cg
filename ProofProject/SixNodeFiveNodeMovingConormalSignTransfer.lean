module

public import ProofProject.SixNodeFiveNodeMovingConormalIncidence
public import ProofProject.SixNodeRootCurvatureSigns

@[expose] public section


/-!
# Endpoint-safe sign transfer across a six-to-five support face

The regularized incidence has a scalar prefactor
`-Q(endpoint) / H`. This module gives that the fixed-sheet signs keep this
prefactor strictly oriented on the *closed* root rectangles, and packages
the resulting transfer from the adjacent five-node conormal to the six-node moving-root response.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A fixed-sheet cubic with the standard node signs stays positive on the
closed lower root interval.  The endpoint cases are included explicitly. -/
theorem sixNode_fixedSheetCubic_pos_on_lowerRootGap_closed
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {P Q : ℝ[X]} {H x : ℝ}
    (hH : 0 < H)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + C H)
    (hQ : SixNodeFixedSheetCubicSigns lam Q)
    (hx : x ∈ Icc (lam 1) (lam 2)) :
    0 < Q.eval x := by
  rcases eq_or_lt_of_le hx.1 with rfl | h1x
  · exact hQ.2.1
  rcases eq_or_lt_of_le hx.2 with rfl | hx2
  · exact hQ.2.2.1
  have hxOpen : x ∈ Ioo (lam 1) (lam 2) := ⟨h1x, hx2⟩
  have hnonzero : ∀ t ∈ Ioo (lam 1) (lam 2), Q.eval t ≠ 0 := by
    intro t ht hzero
    have heval := sixNode_fixedSheet_eval (t := t) hfixed
    rw [hzero, mul_zero] at heval
    linarith [sixNodeNodalPolynomial_pos_on_one_two hord ht]
  rcases lt_or_gt_of_ne (hnonzero x hxOpen) with hneg | hpos
  · obtain ⟨t, ht, htzero⟩ :=
      polynomial_exists_root_Ioo_of_eval_pos_neg h1x hQ.2.1 hneg
    exact False.elim
      ((hnonzero t ⟨ht.1, lt_trans ht.2 hx2⟩) htzero)
  · exact hpos

/-- Reflected closed upper-root sign. -/
theorem sixNode_fixedSheetCubic_neg_on_upperRootGap_closed
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {P Q : ℝ[X]} {H x : ℝ}
    (hH : 0 < H)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + C H)
    (hQ : SixNodeFixedSheetCubicSigns lam Q)
    (hx : x ∈ Icc (lam 3) (lam 4)) :
    Q.eval x < 0 := by
  rcases eq_or_lt_of_le hx.1 with rfl | h3x
  · exact hQ.2.2.2.1
  rcases eq_or_lt_of_le hx.2 with rfl | hx4
  · exact hQ.2.2.2.2.1
  have hxOpen : x ∈ Ioo (lam 3) (lam 4) := ⟨h3x, hx4⟩
  have hnonzero : ∀ t ∈ Ioo (lam 3) (lam 4), Q.eval t ≠ 0 := by
    intro t ht hzero
    have heval := sixNode_fixedSheet_eval (t := t) hfixed
    rw [hzero, mul_zero] at heval
    linarith [sixNodeNodalPolynomial_pos_on_three_four hord ht]
  rcases lt_or_gt_of_ne (hnonzero x hxOpen) with hneg | hpos
  · exact hneg
  · obtain ⟨t, ht, htzero⟩ :=
      polynomial_exists_root_Ioo_of_eval_neg_pos h3x hQ.2.2.2.1 hpos
    exact False.elim
      ((hnonzero t ⟨ht.1, lt_trans ht.2 hx4⟩) htzero)

/-- A negative adjacent-face conormal transfers to a strictly positive
lower moving-root response. -/
theorem sixNode_lowerMovingResponse_pos_of_faceConormal_neg
    {alpha : Fin 6} {lam w : Fin 6 → ℝ} (eta : κ → ℝ)
    {rho sigma : ℝ} (k : κ)
    (hlam : Function.Injective lam)
    (halpha : lam alpha = sigma)
    (hzero : w alpha = 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, rho), 0))
    (hH : 0 < threeStepWeightEnergy lam w)
    (hQrho : 0 <
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam w)).eval rho)
    (hface :
      (fderiv ℝ
        (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
          (Pi.single k 1) < 0) :
    0 < (fderiv ℝ
      (sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
        ((w, rho), 0)) (sixNodeExternalJointDirection k) := by
  have hinc := sixNodeFiveNodeLowerMovingConormalIncidenceAt_of_face_regular
    eta k hlam halpha hzero henergyNext hproduct hfixed hK hrs hregular
  rw [hinc] at hface
  have hscale :
      -(sixNodeCanonicalCubic lam
          (threeStepWeightMap lam w)).eval rho /
          threeStepWeightEnergy lam w < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hQrho) hH
  rcases (mul_neg_iff.mp hface) with hbad | hgood
  · exfalso
    linarith
  · exact hgood.2

/-- A positive adjacent-face conormal transfers to a strictly positive
upper moving-root response. -/
theorem sixNode_upperMovingResponse_pos_of_faceConormal_pos
    {alpha : Fin 6} {lam w : Fin 6 → ℝ} (eta : κ → ℝ)
    {rho sigma : ℝ} (k : κ)
    (hlam : Function.Injective lam)
    (halpha : lam alpha = rho)
    (hzero : w alpha = 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, sigma), 0))
    (hH : 0 < threeStepWeightEnergy lam w)
    (hQsigma :
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam w)).eval sigma < 0)
    (hface : 0 <
      (fderiv ℝ
        (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
          (Pi.single k 1)) :
    0 < (fderiv ℝ
      (sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
        ((w, sigma), 0)) (sixNodeExternalJointDirection k) := by
  have hinc := sixNodeFiveNodeUpperMovingConormalIncidenceAt_of_face_regular
    eta k hlam halpha hzero henergyNext hproduct hfixed hK hrs hregular
  rw [hinc] at hface
  have hscale : 0 <
      -(sixNodeCanonicalCubic lam
          (threeStepWeightMap lam w)).eval sigma /
          threeStepWeightEnergy lam w :=
    div_pos (neg_pos.mpr hQsigma) hH
  rcases (mul_pos_iff.mp hface) with hgood | hbad
  · exact hgood.2
  · exfalso
    linarith

end

end ProofProject
