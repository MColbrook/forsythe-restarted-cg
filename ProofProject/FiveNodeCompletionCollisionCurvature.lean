module

public import ProofProject.FiveNodeCompletionTransverseUnforced

@[expose] public section


/-!
# Collision-safe five-node curvature algebra

This module treats the polynomial response calculation needed on a virtual
five-node face when the two completed cubics may have a common root. The
calculation uses only division with remainder by the two monic cubics; it
never divides by their resultant.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 2000000

/-- An affine polynomial is recovered from its slope and its value at one
point. -/
theorem affinePolynomial_eq_slope_mul_X_sub_add_eval
    {u : Polynomial ℝ} (hu : u.natDegree ≤ 1) (theta : ℝ) :
    u = Polynomial.C (u.coeff 1) *
          (Polynomial.X - Polynomial.C theta) +
        Polynomial.C (u.eval theta) := by
  calc
    u = Polynomial.C (u.coeff 1) * Polynomial.X +
        Polynomial.C (u.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hu
    _ = Polynomial.C (u.coeff 1) *
          (Polynomial.X - Polynomial.C theta) +
        Polynomial.C (u.eval theta) := by
      rw [affinePolynomial_eval_eq_coefficients hu]
      simp only [map_add, map_mul]
      ring

/-- Division of the affine five-node forcing by both completed cubics.

Here `L = X-alpha`, `M = X-theta`, and the two hypotheses are precisely the
fixed product equation and its first variation.  The formula is valid even
if `P` and `Q` have a common root. -/
theorem fiveNode_affineForcing_remainder_decompositions
    {P Q D5 u S : Polynomial ℝ} {C c h alpha theta : ℝ}
    (hu : u.natDegree ≤ 1)
    (hfixed :
      P * Q = (Polynomial.X - Polynomial.C alpha) * D5 +
        Polynomial.C C)
    (hfirst :
      (Polynomial.X - Polynomial.C theta) * S =
        D5 * u + Polynomial.C h *
          (Polynomial.X - Polynomial.C theta) + Polynomial.C (C * c)) :
    let JP := sixNodeDividedDifference P theta
    let JQ := sixNodeDividedDifference Q theta
    let m := u.coeff 1
    let utheta := u.eval theta
    let L := Polynomial.X - Polynomial.C alpha
    let RQ := Polynomial.C h * L + Polynomial.C (C * (c - m)) +
      Polynomial.C (P.eval theta * utheta) * JQ
    let RP := Polynomial.C h * L + Polynomial.C (C * (c - m)) +
      Polynomial.C (Q.eval theta * utheta) * JP
    L * S = Q *
        (Polynomial.C m * P + Polynomial.C utheta * JP) + RQ ∧
      L * S = P *
        (Polynomial.C m * Q + Polynomial.C utheta * JQ) + RP := by
  dsimp only
  let L := Polynomial.X - Polynomial.C alpha
  let M := Polynomial.X - Polynomial.C theta
  let JP := sixNodeDividedDifference P theta
  let JQ := sixNodeDividedDifference Q theta
  let m := u.coeff 1
  let utheta := u.eval theta
  have huform : u = Polynomial.C m * M + Polynomial.C utheta := by
    simpa [m, M, utheta] using
      (affinePolynomial_eq_slope_mul_X_sub_add_eval hu theta)
  have hJP : M * JP + Polynomial.C (P.eval theta) = P := by
    simpa [M, JP] using sixNodeDividedDifference_factor P theta
  have hJQ : M * JQ + Polynomial.C (Q.eval theta) = Q := by
    simpa [M, JQ] using sixNodeDividedDifference_factor Q theta
  have hc : D5.eval theta * utheta + C * c = 0 := by
    have he := congrArg (fun G : Polynomial ℝ ↦ G.eval theta) hfirst
    simpa [M, utheta] using he.symm
  have hfixedTheta :
      P.eval theta * Q.eval theta =
        (theta - alpha) * D5.eval theta + C := by
    have he := congrArg (fun G : Polynomial ℝ ↦ G.eval theta) hfixed
    simpa using he
  have hconst :
      -(utheta * (P.eval theta * Q.eval theta)) =
        C * c * (theta - alpha) - C * utheta := by
    linear_combination
      -(utheta) * hfixedTheta - (theta - alpha) * hc
  have hLD : L * D5 = P * Q - Polynomial.C C := by
    dsimp only [L]
    linear_combination -hfixed
  have hPQform :
      P * Q * u = P * Q *
        (Polynomial.C m * M + Polynomial.C utheta) := by
    rw [huform]
  have hJPsub : M * JP = P - Polynomial.C (P.eval theta) := by
    linear_combination hJP
  have hJQsub : M * JQ = Q - Polynomial.C (Q.eval theta) := by
    linear_combination hJQ
  have hdivisionQ :
      M * (Q * (Polynomial.C m * P + Polynomial.C utheta * JP) +
        (Polynomial.C h * L + Polynomial.C (C * (c - m)) +
          Polynomial.C (P.eval theta * utheta) * JQ)) =
        P * Q * (Polynomial.C m * M + Polynomial.C utheta) +
          Polynomial.C h * L * M + Polynomial.C (C * (c - m)) * M +
          Polynomial.C (-(utheta * (P.eval theta * Q.eval theta))) := by
    rw [show M * (Q * (Polynomial.C m * P + Polynomial.C utheta * JP) +
        (Polynomial.C h * L + Polynomial.C (C * (c - m)) +
          Polynomial.C (P.eval theta * utheta) * JQ)) =
      Polynomial.C m * P * Q * M +
        Polynomial.C utheta * Q * (M * JP) +
        Polynomial.C h * L * M + Polynomial.C (C * (c - m)) * M +
        Polynomial.C (P.eval theta * utheta) * (M * JQ) by ring,
      hJPsub, hJQsub]
    simp only [map_mul, map_neg, map_sub]
    ring
  have hdivisionP :
      M * (P * (Polynomial.C m * Q + Polynomial.C utheta * JQ) +
        (Polynomial.C h * L + Polynomial.C (C * (c - m)) +
          Polynomial.C (Q.eval theta * utheta) * JP)) =
        P * Q * (Polynomial.C m * M + Polynomial.C utheta) +
          Polynomial.C h * L * M + Polynomial.C (C * (c - m)) * M +
          Polynomial.C (-(utheta * (P.eval theta * Q.eval theta))) := by
    rw [show M * (P * (Polynomial.C m * Q + Polynomial.C utheta * JQ) +
        (Polynomial.C h * L + Polynomial.C (C * (c - m)) +
          Polynomial.C (Q.eval theta * utheta) * JP)) =
      Polynomial.C m * P * Q * M +
        Polynomial.C utheta * P * (M * JQ) +
        Polynomial.C h * L * M + Polynomial.C (C * (c - m)) * M +
        Polynomial.C (Q.eval theta * utheta) * (M * JP) by ring,
      hJQsub, hJPsub]
    simp only [map_mul, map_neg, map_sub]
    ring
  have hMne : M ≠ 0 :=
    (Polynomial.isMonicOfDegree_X_sub_one theta).monic.ne_zero
  constructor
  · apply mul_left_cancel₀ hMne
    rw [show M * (L * S) = L * (M * S) by ring]
    rw [show M * S = D5 * u + Polynomial.C h * M +
        Polynomial.C (C * c) by simpa [M] using hfirst]
    have hsource :
        L * (D5 * u + Polynomial.C h * M + Polynomial.C (C * c)) =
          P * Q * u + Polynomial.C h * L * M +
            Polynomial.C (C * (c - m)) * M +
            Polynomial.C (C * c * (theta - alpha) - C * utheta) := by
      calc
        L * (D5 * u + Polynomial.C h * M + Polynomial.C (C * c)) =
            (L * D5) * u + Polynomial.C h * L * M +
              Polynomial.C (C * c) * L := by ring
        _ = (P * Q - Polynomial.C C) * u +
              Polynomial.C h * L * M + Polynomial.C (C * c) * L := by
            rw [hLD]
        _ = P * Q * u + Polynomial.C h * L * M +
              Polynomial.C (C * (c - m)) * M +
              Polynomial.C (C * c * (theta - alpha) - C * utheta) := by
            rw [huform]
            dsimp only [L, M]
            simp only [map_sub, map_mul]
            ring
    rw [hsource, ← hconst]
    rw [hPQform]
    rw [hdivisionQ]
  · apply mul_left_cancel₀ hMne
    rw [show M * (L * S) = L * (M * S) by ring]
    rw [show M * S = D5 * u + Polynomial.C h * M +
        Polynomial.C (C * c) by simpa [M] using hfirst]
    have hsource :
        L * (D5 * u + Polynomial.C h * M + Polynomial.C (C * c)) =
          P * Q * u + Polynomial.C h * L * M +
            Polynomial.C (C * (c - m)) * M +
            Polynomial.C (C * c * (theta - alpha) - C * utheta) := by
      calc
        L * (D5 * u + Polynomial.C h * M + Polynomial.C (C * c)) =
            (L * D5) * u + Polynomial.C h * L * M +
              Polynomial.C (C * c) * L := by ring
        _ = (P * Q - Polynomial.C C) * u +
              Polynomial.C h * L * M + Polynomial.C (C * c) * L := by
            rw [hLD]
        _ = P * Q * u + Polynomial.C h * L * M +
              Polynomial.C (C * (c - m)) * M +
              Polynomial.C (C * c * (theta - alpha) - C * utheta) := by
            rw [huform]
            dsimp only [L, M]
            simp only [map_sub, map_mul]
            ring
    rw [hsource, ← hconst]
    rw [hPQform]
    rw [hdivisionP]

/-- Scalar evaluation of the two collision-safe remainders.  The identity
is written without dividing by the tangent value `utheta`, so it also covers
the zero tangent component. -/
theorem fiveNode_affineForcing_remainder_sum_identity
    {C c d m ualpha utheta pAlpha qAlpha pTheta qTheta
      jP jQ g : ℝ}
    (hg : g ≠ 0) (hpAlpha : pAlpha ≠ 0) (hqAlpha : qAlpha ≠ 0)
    (hbase : pAlpha * qAlpha = C)
    (hother : pTheta * qTheta = C - g * d)
    (hc : d * utheta + C * c = 0)
    (huaffine : ualpha = m * g + utheta)
    (hjP : g * jP + pTheta = pAlpha)
    (hjQ : g * jQ + qTheta = qAlpha) :
    -(c *
        ((C * (c - m) + pTheta * utheta * jQ) +
          (C * (c - m) + qTheta * utheta * jP))) /
        (pAlpha * qAlpha) =
      c * (2 * ualpha / g - utheta / g *
        (pTheta / pAlpha + qTheta / qAlpha)) := by
  have hjP' : jP = (pAlpha - pTheta) / g := by
    apply (eq_div_iff hg).2
    linarith
  have hjQ' : jQ = (qAlpha - qTheta) / g := by
    apply (eq_div_iff hg).2
    linarith
  have hm : m = (ualpha - utheta) / g := by
    apply (eq_div_iff hg).2
    linarith
  have htail :
      utheta * pTheta * qTheta = C * utheta + C * c * g := by
    linear_combination utheta * hother - g * hc
  have hsum :
      (C * (c - m) + pTheta * utheta * jQ) +
          (C * (c - m) + qTheta * utheta * jP) =
        -C * (2 * ualpha / g - utheta / g *
          (pTheta / pAlpha + qTheta / qAlpha)) := by
    rw [hjP', hjQ', hm]
    calc
      (C * (c - (ualpha - utheta) / g) +
            pTheta * utheta * ((qAlpha - qTheta) / g)) +
          (C * (c - (ualpha - utheta) / g) +
            qTheta * utheta * ((pAlpha - pTheta) / g)) =
          2 * C * c - 2 * C * (ualpha - utheta) / g +
            utheta / g *
              (pTheta * qAlpha + qTheta * pAlpha -
                2 * pTheta * qTheta) := by ring
      _ = -2 * C * ualpha / g +
          utheta / g * (pTheta * qAlpha + qTheta * pAlpha) := by
        field_simp [hg]
        linear_combination -2 * htail
      _ = -C * (2 * ualpha / g - utheta / g *
          (pTheta / pAlpha + qTheta / qAlpha)) := by
        rw [← hbase]
        field_simp [hg, hpAlpha, hqAlpha]
        ring
  rw [hsum, hbase]
  have hC : C ≠ 0 := by
    rw [← hbase]
    exact mul_ne_zero hpAlpha hqAlpha
  field_simp [hC]



/-- A two-phase curvature response for an arbitrary polynomial forcing.

The forcing is reduced independently modulo the two monic cubics.  Only the
values of the two quadratic remainders at the distinguished root survive.
In particular, no coprimality hypothesis on `P` and `Q` is needed. -/
theorem twoPhase_generalForcingResponse_eval
    {P Q D K F tQ tP RQ RP a k b ell r s : Polynomial ℝ}
    {C eta zeta rho : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hPrho : P.eval rho ≠ 0) (hQrho : Q.eval rho ≠ 0)
    (hfixed : P * Q = D + Polynomial.C C)
    (hKrho : K.eval rho = 0) (hFrho : F.eval rho = 0)
    (hKdeg : K.natDegree ≤ 2)
    (ha : a.natDegree ≤ 1) (hk : k.natDegree ≤ 1)
    (hb : b.natDegree ≤ 1) (hell : ell.natDegree ≤ 1)
    (hRQdeg : RQ.natDegree ≤ 2) (hRPdeg : RP.natDegree ≤ 2)
    (hforceQ : F = Q * tQ + RQ)
    (hforceP : F = P * tP + RP)
    (hphaseOne :
      K * Q * r + F =
        D * a + Polynomial.C eta * K + Polynomial.C C * k)
    (hphaseTwo :
      Polynomial.C C * k + K * r * Q + K * P * s + F + F =
        D * b + Polynomial.C zeta * K + Polynomial.C C * ell) :
    b.eval rho =
      -(RQ.eval rho + RP.eval rho) / (P.eval rho * Q.eval rho) := by
  let A := -Polynomial.C C * a + Polynomial.C eta * K +
    Polynomial.C C * k
  let A₂ := -Polynomial.C C * a + Polynomial.C eta * K +
    Polynomial.C C * (k + k) + RP
  let B₂ := -Polynomial.C C * b + Polynomial.C zeta * K +
    Polynomial.C C * ell
  have hD : D = P * Q - Polynomial.C C := by
    calc
      D = (D + Polynomial.C C) - Polynomial.C C := by ring
      _ = P * Q - Polynomial.C C := by rw [← hfixed]
  have hRQeq : RQ = Q * (P * a - K * r - tQ) + A := by
    calc
      RQ = F - Q * tQ := by rw [hforceQ]; ring
      _ = (D * a + Polynomial.C eta * K + Polynomial.C C * k -
          K * Q * r) - Q * tQ := by rw [← hphaseOne]; ring
      _ = Q * (P * a - K * r - tQ) + A := by
        rw [hD]
        dsimp [A]
        ring
  have ha2 : a.natDegree ≤ 2 := ha.trans (by omega)
  have hk2 : k.natDegree ≤ 2 := hk.trans (by omega)
  have hb2 : b.natDegree ≤ 2 := hb.trans (by omega)
  have hell2 : ell.natDegree ≤ 2 := hell.trans (by omega)
  have hAdeg : A.natDegree ≤ 2 := by
    dsimp [A]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_add_le _ _).trans
      exact max_le
        (by simpa only [map_neg] using
          ((Polynomial.natDegree_C_mul_le (-C) a).trans ha2))
        ((Polynomial.natDegree_C_mul_le eta K).trans hKdeg)
    · exact (Polynomial.natDegree_C_mul_le C k).trans hk2
  have hRQlow : RQ = A := by
    apply polynomial_eq_of_sub_dvd_monicCubic hQ hRQdeg hAdeg
    refine ⟨P * a - K * r - tQ, ?_⟩
    rw [hRQeq]
    ring
  have hfactorTwo : C * k.eval rho =
      D.eval rho * b.eval rho + C * ell.eval rho := by
    have he := congrArg (fun G : Polynomial ℝ ↦ G.eval rho) hphaseTwo
    simp only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, hKrho, hFrho, zero_mul, mul_zero, add_zero] at he
    exact he
  have hleft :
      Polynomial.C C * k + K * r * Q + K * P * s + F + F =
        P * (Q * a + K * s + tP) + A₂ := by
    calc
      Polynomial.C C * k + K * r * Q + K * P * s + F + F =
          (K * Q * r + F) + K * P * s + F +
            Polynomial.C C * k := by ring
      _ = (D * a + Polynomial.C eta * K + Polynomial.C C * k) +
          K * P * s + F + Polynomial.C C * k := by rw [hphaseOne]
      _ = (D * a + Polynomial.C eta * K + Polynomial.C C * k) +
          K * P * s + (P * tP + RP) + Polynomial.C C * k := by
            rw [hforceP]
      _ = P * (Q * a + K * s + tP) + A₂ := by
        rw [hD]
        dsimp [A₂]
        ring
  have hright :
      D * b + Polynomial.C zeta * K + Polynomial.C C * ell =
        P * (Q * b) + B₂ := by
    rw [hD]
    dsimp [B₂]
    ring
  have hA₂eq : A₂ =
      P * (Q * b - (Q * a + K * s + tP)) + B₂ := by
    calc
      A₂ = (P * (Q * a + K * s + tP) + A₂) -
          P * (Q * a + K * s + tP) := by ring
      _ = (P * (Q * b) + B₂) -
          P * (Q * a + K * s + tP) := by
        rw [← hright, ← hphaseTwo, hleft]
      _ = _ := by ring
  have hA₂deg : A₂.natDegree ≤ 2 := by
    dsimp [A₂]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_add_le _ _).trans
        exact max_le
          (by simpa only [map_neg] using
            ((Polynomial.natDegree_C_mul_le (-C) a).trans ha2))
          ((Polynomial.natDegree_C_mul_le eta K).trans hKdeg)
      · exact (Polynomial.natDegree_C_mul_le C (k + k)).trans
          ((Polynomial.natDegree_add_le _ _).trans
            ((max_le hk hk).trans (by omega)))
    · exact hRPdeg
  have hB₂deg : B₂.natDegree ≤ 2 := by
    dsimp [B₂]
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_add_le _ _).trans
      exact max_le
        (by simpa only [map_neg] using
          ((Polynomial.natDegree_C_mul_le (-C) b).trans hb2))
        ((Polynomial.natDegree_C_mul_le zeta K).trans hKdeg)
    · exact (Polynomial.natDegree_C_mul_le C ell).trans hell2
  have hA₂low : A₂ = B₂ := by
    apply polynomial_eq_of_sub_dvd_monicCubic hP hA₂deg hB₂deg
    refine ⟨Q * b - (Q * a + K * s + tP), ?_⟩
    rw [hA₂eq]
    ring
  have hreducedOne : RQ.eval rho =
      -C * a.eval rho + C * k.eval rho := by
    have he := congrArg (fun G : Polynomial ℝ ↦ G.eval rho) hRQlow
    simpa [A, hKrho] using he
  have hreducedTwo :
      -C * a.eval rho + 2 * C * k.eval rho + RP.eval rho =
        -C * b.eval rho + C * ell.eval rho := by
    have he := congrArg (fun G : Polynomial ℝ ↦ G.eval rho) hA₂low
    simp only [A₂, B₂, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_neg, Polynomial.eval_C, hKrho, mul_zero,
      add_zero] at he
    linear_combination he
  have hfixedEval : P.eval rho * Q.eval rho = D.eval rho + C := by
    exact sixNode_fixedSheet_eval (t := rho) hfixed
  apply (eq_div_iff (mul_ne_zero hPrho hQrho)).2
  rw [hfixedEval]
  linarith

end

end ProofProject
