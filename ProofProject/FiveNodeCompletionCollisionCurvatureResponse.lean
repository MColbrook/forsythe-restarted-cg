module

public import ProofProject.FiveNodeCompletionCollisionCurvature

@[expose] public section


/-!
# Collision-safe affine response formula
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 2000000

/-- The collision-safe two-phase response driven by an arbitrary affine
factor-normal tangent.  This is the common-root replacement for the usual
Sylvester-inverse curvature calculation. -/
theorem fiveNode_affineForcing_twoPhase_response_eval
    {P Q D5 u S a k b ell r s : Polynomial ℝ}
    {C c h eta zeta alpha theta : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hC : C ≠ 0) (hgap : alpha ≠ theta)
    (hu : u.natDegree ≤ 1)
    (ha : a.natDegree ≤ 1) (hk : k.natDegree ≤ 1)
    (hb : b.natDegree ≤ 1) (hell : ell.natDegree ≤ 1)
    (hfixed :
      P * Q = (Polynomial.X - Polynomial.C alpha) * D5 +
        Polynomial.C C)
    (hfirst :
      (Polynomial.X - Polynomial.C theta) * S =
        D5 * u + Polynomial.C h *
          (Polynomial.X - Polynomial.C theta) + Polynomial.C (C * c))
    (hphaseOne :
      ((Polynomial.X - Polynomial.C alpha) *
          (Polynomial.X - Polynomial.C theta)) * Q * r +
          Polynomial.C c *
            ((Polynomial.X - Polynomial.C alpha) * S) =
        ((Polynomial.X - Polynomial.C alpha) * D5) * a +
          Polynomial.C eta *
            ((Polynomial.X - Polynomial.C alpha) *
              (Polynomial.X - Polynomial.C theta)) +
          Polynomial.C C * k)
    (hphaseTwo :
      Polynomial.C C * k +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * r * Q +
          ((Polynomial.X - Polynomial.C alpha) *
            (Polynomial.X - Polynomial.C theta)) * P * s +
          Polynomial.C c *
              ((Polynomial.X - Polynomial.C alpha) * S) +
          Polynomial.C c *
              ((Polynomial.X - Polynomial.C alpha) * S) =
        ((Polynomial.X - Polynomial.C alpha) * D5) * b +
          Polynomial.C zeta *
            ((Polynomial.X - Polynomial.C alpha) *
              (Polynomial.X - Polynomial.C theta)) +
          Polynomial.C C * ell) :
    b.eval alpha = c *
      (2 * u.eval alpha / (alpha - theta) -
        u.eval theta / (alpha - theta) *
          (P.eval theta / P.eval alpha +
            Q.eval theta / Q.eval alpha)) := by
  let L := Polynomial.X - Polynomial.C alpha
  let M := Polynomial.X - Polynomial.C theta
  let K := L * M
  let D := L * D5
  let F := Polynomial.C c * (L * S)
  let JP := sixNodeDividedDifference P theta
  let JQ := sixNodeDividedDifference Q theta
  let m := u.coeff 1
  let utheta := u.eval theta
  let tQ₀ := Polynomial.C m * P + Polynomial.C utheta * JP
  let tP₀ := Polynomial.C m * Q + Polynomial.C utheta * JQ
  let RQ₀ := Polynomial.C h * L + Polynomial.C (C * (c - m)) +
    Polynomial.C (P.eval theta * utheta) * JQ
  let RP₀ := Polynomial.C h * L + Polynomial.C (C * (c - m)) +
    Polynomial.C (Q.eval theta * utheta) * JP
  let tQ := Polynomial.C c * tQ₀
  let tP := Polynomial.C c * tP₀
  let RQ := Polynomial.C c * RQ₀
  let RP := Polynomial.C c * RP₀
  have hdecomp := fiveNode_affineForcing_remainder_decompositions
    (P := P) (Q := Q) (D5 := D5) (u := u) (S := S)
    (C := C) (c := c) (h := h) (alpha := alpha) (theta := theta)
    hu hfixed hfirst
  have hdecompQ : L * S = Q * tQ₀ + RQ₀ := by
    simpa [L, JP, JQ, m, utheta, tQ₀, RQ₀] using hdecomp.1
  have hdecompP : L * S = P * tP₀ + RP₀ := by
    simpa [L, JP, JQ, m, utheta, tP₀, RP₀] using hdecomp.2
  have hforceQ : F = Q * tQ + RQ := by
    dsimp only [F, tQ, RQ]
    rw [hdecompQ]
    ring
  have hforceP : F = P * tP + RP := by
    dsimp only [F, tP, RP]
    rw [hdecompP]
    ring
  have hJQdeg : JQ.natDegree ≤ 2 := by
    dsimp [JQ]
    exact sixNodeDividedDifference_natDegree_le_two hQ.natDegree_eq.le theta
  have hJPdeg : JP.natDegree ≤ 2 := by
    dsimp [JP]
    exact sixNodeDividedDifference_natDegree_le_two hP.natDegree_eq.le theta
  have hLdeg : L.natDegree ≤ 1 := by
    exact (Polynomial.isMonicOfDegree_X_sub_one alpha).natDegree_eq.le
  have hconstdeg (x : ℝ) : (Polynomial.C x).natDegree ≤ 2 := by simp
  have hRQ₀deg : RQ₀.natDegree ≤ 2 := by
    dsimp only [RQ₀]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_add_le _ _).trans
      exact max_le
        ((Polynomial.natDegree_C_mul_le h L).trans (hLdeg.trans (by omega)))
        (hconstdeg (C * (c - m)))
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hJQdeg
  have hRP₀deg : RP₀.natDegree ≤ 2 := by
    dsimp only [RP₀]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_add_le _ _).trans
      exact max_le
        ((Polynomial.natDegree_C_mul_le h L).trans (hLdeg.trans (by omega)))
        (hconstdeg (C * (c - m)))
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hJPdeg
  have hRQdeg : RQ.natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le c RQ₀).trans hRQ₀deg
  have hRPdeg : RP.natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le c RP₀).trans hRP₀deg
  have hKdeg : K.natDegree ≤ 2 := by
    rw [show K.natDegree = 2 by
      dsimp [K, L, M]
      exact ((Polynomial.isMonicOfDegree_X_sub_one alpha).mul
        (Polynomial.isMonicOfDegree_X_sub_one theta)).natDegree_eq]
  have hfixedD : P * Q = D + Polynomial.C C := by
    simpa [D, L] using hfixed
  have hbase : P.eval alpha * Q.eval alpha = C := by
    have he := congrArg (fun G : Polynomial ℝ ↦ G.eval alpha) hfixed
    simpa using he
  have hprod : P.eval alpha * Q.eval alpha ≠ 0 := by
    rw [hbase]
    exact hC
  have hPalpha : P.eval alpha ≠ 0 := fun hp ↦ hprod (by rw [hp, zero_mul])
  have hQalpha : Q.eval alpha ≠ 0 := fun hq ↦ hprod (by rw [hq, mul_zero])
  have hresponse := twoPhase_generalForcingResponse_eval
    (P := P) (Q := Q) (D := D) (K := K) (F := F)
    (tQ := tQ) (tP := tP) (RQ := RQ) (RP := RP)
    (a := a) (k := k) (b := b) (ell := ell) (r := r) (s := s)
    (C := C) (eta := eta) (zeta := zeta) (rho := alpha)
    hP hQ hPalpha hQalpha hfixedD
    (by simp [K, L]) (by simp [F, L]) hKdeg ha hk hb hell
    hRQdeg hRPdeg hforceQ hforceP
    (by simpa [K, D, F, L, M] using hphaseOne)
    (by simpa [K, D, F, L, M] using hphaseTwo)
  have hother :
      P.eval theta * Q.eval theta =
        C - (alpha - theta) * D5.eval theta := by
    have he := congrArg (fun G : Polynomial ℝ ↦ G.eval theta) hfixed
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at he
    linarith
  have hc : D5.eval theta * utheta + C * c = 0 := by
    have he := congrArg (fun G : Polynomial ℝ ↦ G.eval theta) hfirst
    simpa [M, utheta] using he.symm
  have huaffine : u.eval alpha = m * (alpha - theta) + utheta := by
    have hα := affinePolynomial_eval_eq_coefficients hu alpha
    have hθ := affinePolynomial_eval_eq_coefficients hu theta
    dsimp only [m, utheta]
    linarith
  have hjP :
      (alpha - theta) * JP.eval alpha + P.eval theta = P.eval alpha := by
    simpa [JP] using sixNodeDividedDifference_eval P theta alpha
  have hjQ :
      (alpha - theta) * JQ.eval alpha + Q.eval theta = Q.eval alpha := by
    simpa [JQ] using sixNodeDividedDifference_eval Q theta alpha
  have hscalar := fiveNode_affineForcing_remainder_sum_identity
    (C := C) (c := c) (d := D5.eval theta) (m := m)
    (ualpha := u.eval alpha) (utheta := utheta)
    (pAlpha := P.eval alpha) (qAlpha := Q.eval alpha)
    (pTheta := P.eval theta) (qTheta := Q.eval theta)
    (jP := JP.eval alpha) (jQ := JQ.eval alpha)
    (g := alpha - theta) (sub_ne_zero.mpr hgap)
    hPalpha hQalpha hbase hother hc huaffine hjP hjQ
  rw [hresponse]
  convert hscalar using 1 <;>
    simp [RQ, RP, RQ₀, RP₀, L, JP, JQ, utheta] <;> ring

end

end ProofProject
