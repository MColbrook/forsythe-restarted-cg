module

public import ProofProject.FiveNodeCompletionTransverseCoordinates
public import ProofProject.FiveNodeAffineJacobiKernelBridge
public import ProofProject.SixNodeCurvature

@[expose] public section


/-!
# Exact signed geometry entering transverse sign condition

This module names the two nonzero coefficients in the transverse recurrence:
the intrinsic missing-root curvature and each external Uvarov response. It
also records the exact conversion from the returned value at the missing
root to the source coordinate `q = sign(alpha-theta) e`.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- Endpoint factorization before division by the endpoint factor and the cubic root gap. -/
def fiveNodeMissingRootCurvature
    (P Q D : ℝ[X]) (C0 theta alpha : ℝ) : ℝ :=
  -D.eval theta / C0 *
    (P.eval theta / P.eval alpha + Q.eval theta / Q.eval alpha)

/-- The negative intrinsic coefficient in the adapted `q` recurrence. -/
def fiveNodeTransverseIntrinsicCoefficient
    (P Q D : ℝ[X]) (C0 theta alpha : ℝ) : ℝ :=
  -(fiveNodeMissingRootCurvature P Q D C0 theta alpha /
    |alpha - theta| ^ 3)

/-- The coefficient of one external squared mass in `q⁺-q`. -/
def fiveNodeTransverseExternalCoefficient
    (theta alpha : ℝ) (response : ℝ[X]) : ℝ :=
  -(Real.sign (alpha - theta) * response.eval alpha /
    (alpha - theta))

theorem fiveNodeMissingRootCurvature_eq_secondRootCurvature
    (P Q D : ℝ[X]) (C0 theta alpha : ℝ) :
    fiveNodeMissingRootCurvature P Q D C0 theta alpha =
      sixNodeSecondRootCurvature P Q D C0 theta alpha := by
  rfl

theorem fiveNodeMissingRootCurvature_eq_firstRootCurvature_swapped
    (P Q D : ℝ[X]) (C0 theta alpha : ℝ) :
    fiveNodeMissingRootCurvature P Q D C0 theta alpha =
      sixNodeFirstRootCurvature P Q D C0 alpha theta := by
  rfl

/-- Exact conversion of the intrinsic half-second returned value at
`alpha` into the coefficient coordinate `q`. -/
theorem fiveNode_transverse_halfSecond_from_missingRootCurvature
    {g a Gamma returnedAtAlpha : ℝ} (hg : g ≠ 0)
    (hreturned : returnedAtAlpha = a ^ 2 / g ^ 2 * Gamma) :
    Real.sign g * (-returnedAtAlpha / g) =
      -(Gamma / |g| ^ 3) * a ^ 2 := by
  rcases lt_or_gt_of_ne hg with hgneg | hgpos
  · rw [hreturned, Real.sign_of_neg hgneg, abs_of_neg hgneg]
    field_simp [hg]
  · rw [hreturned, Real.sign_of_pos hgpos, abs_of_pos hgpos]
    field_simp [hg]

/-- Lower-root ordering: the Jacobi chart makes strictly positive. -/
theorem fiveNodeMissingRootCurvature_pos_of_lowerJacobiChart
    {theta alpha a b c A B f C0 : ℝ} {D : ℝ[X]}
    (hthetaAlpha : theta < alpha)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hDtheta : 0 < D.eval theta) :
    0 < fiveNodeMissingRootCurvature
      (fiveNodeAffinePhaseCubic theta alpha a b c)
      (fiveNodeAffinePhaseCubic theta alpha A B f)
      D C0 theta alpha := by
  have hgap : 0 < alpha - theta := sub_pos.mpr hthetaAlpha
  have hPtheta : 0 <
      (fiveNodeAffinePhaseCubic theta alpha a b c).eval theta := by
    simp [fiveNodeAffinePhaseCubic, fiveNodeAffineSecondKind]
    positivity
  have hQtheta : 0 <
      (fiveNodeAffinePhaseCubic theta alpha A B f).eval theta := by
    simp [fiveNodeAffinePhaseCubic, fiveNodeAffineSecondKind]
    positivity
  have hPalpha :
      (fiveNodeAffinePhaseCubic theta alpha a b c).eval alpha < 0 := by
    simp [fiveNodeAffinePhaseCubic, fiveNodeAffineSecondKind]
    have htail : 0 < alpha - (theta + (alpha - theta) * c) := by
      rw [show alpha - (theta + (alpha - theta) * c) =
        (alpha - theta) * (1 - c) by ring]
      exact mul_pos hgap (sub_pos.mpr hc1)
    exact mul_pos (mul_pos (sq_pos_of_pos hgap) hb) htail
  have hQalpha :
      (fiveNodeAffinePhaseCubic theta alpha A B f).eval alpha < 0 := by
    simp [fiveNodeAffinePhaseCubic, fiveNodeAffineSecondKind]
    have htail : 0 < alpha - (theta + (alpha - theta) * f) := by
      rw [show alpha - (theta + (alpha - theta) * f) =
        (alpha - theta) * (1 - f) by ring]
      exact mul_pos hgap (sub_pos.mpr hf1)
    exact mul_pos (mul_pos (sq_pos_of_pos hgap) hB) htail
  rw [fiveNodeMissingRootCurvature_eq_secondRootCurvature]
  exact sixNodeSecondRootCurvature_pos hC0 hDtheta
    hPtheta hQtheta hPalpha hQalpha

/-- Reflected upper-root ordering. -/
theorem fiveNodeMissingRootCurvature_pos_of_upperJacobiChart
    {alpha theta a b c A B f C0 : ℝ} {D : ℝ[X]}
    (halphaTheta : alpha < theta)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hDtheta : 0 < D.eval theta) :
    0 < fiveNodeMissingRootCurvature
      (fiveNodeAffinePhaseCubic alpha theta a b c)
      (fiveNodeAffinePhaseCubic alpha theta A B f)
      D C0 theta alpha := by
  have hgap : 0 < theta - alpha := sub_pos.mpr halphaTheta
  have hPalpha : 0 <
      (fiveNodeAffinePhaseCubic alpha theta a b c).eval alpha := by
    simp [fiveNodeAffinePhaseCubic, fiveNodeAffineSecondKind]
    positivity
  have hQalpha : 0 <
      (fiveNodeAffinePhaseCubic alpha theta A B f).eval alpha := by
    simp [fiveNodeAffinePhaseCubic, fiveNodeAffineSecondKind]
    positivity
  have hPtheta :
      (fiveNodeAffinePhaseCubic alpha theta a b c).eval theta < 0 := by
    simp [fiveNodeAffinePhaseCubic, fiveNodeAffineSecondKind]
    have htail : 0 < theta - (alpha + (theta - alpha) * c) := by
      rw [show theta - (alpha + (theta - alpha) * c) =
        (theta - alpha) * (1 - c) by ring]
      exact mul_pos hgap (sub_pos.mpr hc1)
    exact mul_pos (mul_pos (sq_pos_of_pos hgap) hb) htail
  have hQtheta :
      (fiveNodeAffinePhaseCubic alpha theta A B f).eval theta < 0 := by
    simp [fiveNodeAffinePhaseCubic, fiveNodeAffineSecondKind]
    have htail : 0 < theta - (alpha + (theta - alpha) * f) := by
      rw [show theta - (alpha + (theta - alpha) * f) =
        (theta - alpha) * (1 - f) by ring]
      exact mul_pos hgap (sub_pos.mpr hf1)
    exact mul_pos (mul_pos (sq_pos_of_pos hgap) hB) htail
  rw [fiveNodeMissingRootCurvature_eq_firstRootCurvature_swapped]
  exact sixNodeFirstRootCurvature_pos hC0 hDtheta
    hPalpha hQalpha hPtheta hQtheta

theorem fiveNodeTransverseIntrinsicCoefficient_neg
    {P Q D : ℝ[X]} {C0 theta alpha : ℝ}
    (hcurv : 0 < fiveNodeMissingRootCurvature P Q D C0 theta alpha)
    (hne : alpha ≠ theta) :
    fiveNodeTransverseIntrinsicCoefficient P Q D C0 theta alpha < 0 := by
  unfold fiveNodeTransverseIntrinsicCoefficient
  have habs : 0 < |alpha - theta| := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact neg_neg_of_pos (div_pos hcurv (pow_pos habs 3))

/-- If `theta < alpha`, every mode on the pivot side (`h < alpha`) has a
strictly negative coefficient in the adapted `q` recurrence. -/
theorem fiveNodeTransverseExternalCoefficient_neg_lower
    {theta alpha a b c A B f h C0 : ℝ}
    (hthetaAlpha : theta < alpha)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hh : h < alpha)
    (hneutral :
      (fiveNodeAffinePhaseCubic theta alpha a b c).eval h *
        (fiveNodeAffinePhaseCubic theta alpha A B f).eval h = -C0) :
    fiveNodeTransverseExternalCoefficient theta alpha
      (fiveNodeAffineExternalResponse theta alpha a b c A B f h) < 0 := by
  have hresponse : 0 <
      (fiveNodeAffineExternalResponse theta alpha a b c A B f h).eval
        alpha :=
    (fiveNodeAffineExternalResponse_eval_sigma_sign hthetaAlpha
      hb hc hc1 hB hf hf1 hC0 (ne_of_lt hh) hneutral).1 hh
  unfold fiveNodeTransverseExternalCoefficient
  rw [Real.sign_of_pos (sub_pos.mpr hthetaAlpha), one_mul]
  have hneg := div_neg_of_neg_of_pos (neg_lt_zero.mpr hresponse)
    (sub_pos.mpr hthetaAlpha)
  simpa only [neg_div] using hneg

/-- Reflected pivot-side sign when `alpha < theta`. -/
theorem fiveNodeTransverseExternalCoefficient_neg_upper
    {alpha theta a b c A B f h C0 : ℝ}
    (halphaTheta : alpha < theta)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hh : alpha < h)
    (hneutral :
      (fiveNodeAffinePhaseCubic alpha theta a b c).eval h *
        (fiveNodeAffinePhaseCubic alpha theta A B f).eval h = -C0) :
    fiveNodeTransverseExternalCoefficient theta alpha
      (fiveNodeAffineExternalResponse alpha theta a b c A B f h) < 0 := by
  have hresponse : 0 <
      (fiveNodeAffineExternalResponse alpha theta a b c A B f h).eval
        alpha :=
    (fiveNodeAffineExternalResponse_eval_rho_sign halphaTheta
      hb hc hc1 hB hf hf1 hC0 (ne_of_lt hh).symm hneutral).1 hh
  unfold fiveNodeTransverseExternalCoefficient
  rw [Real.sign_of_neg (sub_neg.mpr halphaTheta)]
  have hgap : alpha - theta < 0 := sub_neg.mpr halphaTheta
  have hdiv := div_neg_of_pos_of_neg hresponse hgap
  simpa only [neg_mul, one_mul, neg_div, neg_neg] using hdiv

end

end ProofProject
