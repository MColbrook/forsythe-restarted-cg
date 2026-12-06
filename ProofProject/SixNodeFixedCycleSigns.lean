module

public import ProofProject.SixNodeRootRectangle
public import ProofProject.SixNodeFixedSheet

@[expose] public section


/-!
# Cubic signs on a positive six-node fixed cycle

This file supplies the sign bridge left explicit in `SixNodeRootRectangle`.
It does not assume cubic interlacing.  Instead, the fixed-sheet identity
`P * Q = D + C`, with `C > 0`, prevents either cubic from changing sign in
the two gaps on which the nodal sextic `D` is positive.  Positive recovery
then puts one zero of the monic second-kind quadratic in each of those gaps.
Factoring that quadratic fixes all six of its nodal signs, and the recovery
identity gives the desired cubic signs `(-,+,+,-,-,+)`.

Thus the only orientation input is the positive constant in the fixed-sheet
identity.  This is exactly the positive product orientation obtained from a
signed restart-three two-cycle; a squared-weight return by itself would
determine only the square of that constant and would not suffice.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

set_option maxHeartbeats 1000000

/-- The six-node nodal sextic is positive between the second and third
ordered nodes. -/
theorem sixNodeNodalPolynomial_pos_on_one_two
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {x : ℝ} (hx : x ∈ Ioo (lam 1) (lam 2)) :
    0 < (sixNodeNodalPolynomial lam).eval x := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have heval : (sixNodeNodalPolynomial lam).eval x =
      (x - lam 0) * (x - lam 1) * (x - lam 2) *
        (x - lam 3) * (x - lam 4) * (x - lam 5) := by
    rw [sixNodeNodalPolynomial, Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ]
    ring
  rw [heval]
  have h0 : 0 < x - lam 0 := sub_pos.mpr (lt_trans h01 hx.1)
  have h1 : 0 < x - lam 1 := sub_pos.mpr hx.1
  have h2 : x - lam 2 < 0 := sub_neg.mpr hx.2
  have h3 : x - lam 3 < 0 := sub_neg.mpr (lt_trans hx.2 h23)
  have h4 : x - lam 4 < 0 :=
    sub_neg.mpr (lt_trans (lt_trans hx.2 h23) h34)
  have h5 : x - lam 5 < 0 :=
    sub_neg.mpr (lt_trans (lt_trans (lt_trans hx.2 h23) h34) h45)
  exact mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (mul_pos h0 h1) h2) h3) h4) h5

/-- The six-node nodal sextic is positive between the fourth and fifth
ordered nodes. -/
theorem sixNodeNodalPolynomial_pos_on_three_four
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {x : ℝ} (hx : x ∈ Ioo (lam 3) (lam 4)) :
    0 < (sixNodeNodalPolynomial lam).eval x := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have heval : (sixNodeNodalPolynomial lam).eval x =
      (x - lam 0) * (x - lam 1) * (x - lam 2) *
        (x - lam 3) * (x - lam 4) * (x - lam 5) := by
    rw [sixNodeNodalPolynomial, Lagrange.eval_nodal]
    simp [Fin.prod_univ_succ]
    ring
  rw [heval]
  have h0 : 0 < x - lam 0 :=
    sub_pos.mpr (lt_trans (lt_trans (lt_trans h01 h12) h23) hx.1)
  have h1 : 0 < x - lam 1 :=
    sub_pos.mpr (lt_trans (lt_trans h12 h23) hx.1)
  have h2 : 0 < x - lam 2 := sub_pos.mpr (lt_trans h23 hx.1)
  have h3 : 0 < x - lam 3 := sub_pos.mpr hx.1
  have h4 : x - lam 4 < 0 := sub_neg.mpr hx.2
  have h5 : x - lam 5 < 0 := sub_neg.mpr (lt_trans hx.2 h45)
  exact mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos h0 h1) h2) h3) h4) h5

/-- On an interval where `D` is positive, a cubic factor of
`P * Q = D + C`, `C > 0`, has endpoint values with positive product.
Endpoint nonvanishing is stated explicitly so this elementary lemma can be
reused independently of the nodal specialization. -/
theorem cubic_endpoint_product_pos_of_fixedSheet_on_nodalPositiveInterval
    {lam : Fin 6 → ℝ} {P Q : ℝ[X]} {C a b : ℝ}
    (hab : a < b)
    (hDpos : ∀ x ∈ Ioo a b, 0 < (sixNodeNodalPolynomial lam).eval x)
    (hC : 0 < C)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + Polynomial.C C)
    (hPa : P.eval a ≠ 0) (hPb : P.eval b ≠ 0) :
    0 < P.eval a * P.eval b := by
  have hnonneg : 0 ≤ P.eval a * P.eval b := by
    by_contra hnot
    have hneg : P.eval a * P.eval b < 0 := lt_of_not_ge hnot
    rcases mul_neg_iff.mp hneg with hsign | hsign
    · obtain ⟨x, hx, hPx⟩ :=
        polynomial_exists_root_Ioo_of_eval_pos_neg hab hsign.1 hsign.2
      have heval := congrArg (fun F : ℝ[X] ↦ F.eval x) hfixed
      simp [Polynomial.eval_mul, hPx] at heval
      linarith [hDpos x hx]
    · obtain ⟨x, hx, hPx⟩ :=
        polynomial_exists_root_Ioo_of_eval_neg_pos hab hsign.1 hsign.2
      have heval := congrArg (fun F : ℝ[X] ↦ F.eval x) hfixed
      simp [Polynomial.eval_mul, hPx] at heval
      linarith [hDpos x hx]
  exact lt_of_le_of_ne hnonneg (mul_ne_zero hPa hPb).symm

/-- A positive recovered six-node phase on a positively oriented fixed
sheet has the cubic signs. -/
theorem SixNodeFactorPhase.cubicSigns_of_positive_fixedSheet
    {lam : Fin 6 → ℝ} {phase : SixNodeFactorPhase lam}
    {Q : ℝ[X]} {C : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hw : ∀ i : Fin 6, 0 < phase.weight i)
    (hH : 0 < phase.energy)
    (hC : 0 < C)
    (hfixed : phase.cubic * Q =
      sixNodeNodalPolynomial lam + Polynomial.C C) :
    SixNodeFixedSheetCubicSigns lam phase.cubic := by
  have hprod : ∀ i : Fin 6,
      phase.cubic.eval (lam i) * Q.eval (lam i) = C :=
    sixNode_product_at_nodes_of_fixedSheet hfixed
  have hPne : ∀ i : Fin 6, phase.cubic.eval (lam i) ≠ 0 := by
    intro i hzero
    have hi := hprod i
    rw [hzero, zero_mul] at hi
    linarith
  have hP12 : 0 < phase.cubic.eval (lam 1) * phase.cubic.eval (lam 2) :=
    cubic_endpoint_product_pos_of_fixedSheet_on_nodalPositiveInterval
      hord.2.1 (fun x hx ↦ sixNodeNodalPolynomial_pos_on_one_two hord hx)
      hC hfixed (hPne 1) (hPne 2)
  have hP34 : 0 < phase.cubic.eval (lam 3) * phase.cubic.eval (lam 4) :=
    cubic_endpoint_product_pos_of_fixedSheet_on_nodalPositiveInterval
      hord.2.2.2.1
      (fun x hx ↦ sixNodeNodalPolynomial_pos_on_three_four hord hx)
      hC hfixed (hPne 3) (hPne 4)
  have hc1 := sixNodeNodalWeight_one_pos hord
  have hc2 := sixNodeNodalWeight_two_neg hord
  have hc3 := sixNodeNodalWeight_three_pos hord
  have hc4 := sixNodeNodalWeight_four_neg hord
  have hroot12 : ∃ rho ∈ Ioo (lam 1) (lam 2),
      phase.secondKind.eval rho = 0 := by
    rcases mul_pos_iff.mp hP12 with hpos | hneg
    · have hK1prod : 0 < phase.energy * sixNodeNodalWeight lam 1 *
          phase.secondKind.eval (lam 1) := by
        rw [← phase.recovery 1]
        exact mul_pos (hw 1) hpos.1
      have hK2prod : 0 < phase.energy * sixNodeNodalWeight lam 2 *
          phase.secondKind.eval (lam 2) := by
        rw [← phase.recovery 2]
        exact mul_pos (hw 2) hpos.2
      have hK1 : 0 < phase.secondKind.eval (lam 1) :=
        pos_of_mul_pos_right hK1prod (mul_pos hH hc1).le
      have hK2 : phase.secondKind.eval (lam 2) < 0 :=
        neg_of_mul_pos_right hK2prod (mul_neg_of_pos_of_neg hH hc2).le
      exact polynomial_exists_root_Ioo_of_eval_pos_neg hord.2.1 hK1 hK2
    · have hK1prod : phase.energy * sixNodeNodalWeight lam 1 *
          phase.secondKind.eval (lam 1) < 0 := by
        rw [← phase.recovery 1]
        exact mul_neg_of_pos_of_neg (hw 1) hneg.1
      have hK2prod : phase.energy * sixNodeNodalWeight lam 2 *
          phase.secondKind.eval (lam 2) < 0 := by
        rw [← phase.recovery 2]
        exact mul_neg_of_pos_of_neg (hw 2) hneg.2
      have hK1 : phase.secondKind.eval (lam 1) < 0 :=
        neg_of_mul_neg_right hK1prod (mul_pos hH hc1).le
      have hK2 : 0 < phase.secondKind.eval (lam 2) :=
        pos_of_mul_neg_right hK2prod (mul_neg_of_pos_of_neg hH hc2).le
      exact polynomial_exists_root_Ioo_of_eval_neg_pos hord.2.1 hK1 hK2
  have hroot34 : ∃ sigma ∈ Ioo (lam 3) (lam 4),
      phase.secondKind.eval sigma = 0 := by
    rcases mul_pos_iff.mp hP34 with hpos | hneg
    · have hK3prod : 0 < phase.energy * sixNodeNodalWeight lam 3 *
          phase.secondKind.eval (lam 3) := by
        rw [← phase.recovery 3]
        exact mul_pos (hw 3) hpos.1
      have hK4prod : 0 < phase.energy * sixNodeNodalWeight lam 4 *
          phase.secondKind.eval (lam 4) := by
        rw [← phase.recovery 4]
        exact mul_pos (hw 4) hpos.2
      have hK3 : 0 < phase.secondKind.eval (lam 3) :=
        pos_of_mul_pos_right hK3prod (mul_pos hH hc3).le
      have hK4 : phase.secondKind.eval (lam 4) < 0 :=
        neg_of_mul_pos_right hK4prod (mul_neg_of_pos_of_neg hH hc4).le
      exact polynomial_exists_root_Ioo_of_eval_pos_neg hord.2.2.2.1 hK3 hK4
    · have hK3prod : phase.energy * sixNodeNodalWeight lam 3 *
          phase.secondKind.eval (lam 3) < 0 := by
        rw [← phase.recovery 3]
        exact mul_neg_of_pos_of_neg (hw 3) hneg.1
      have hK4prod : phase.energy * sixNodeNodalWeight lam 4 *
          phase.secondKind.eval (lam 4) < 0 := by
        rw [← phase.recovery 4]
        exact mul_neg_of_pos_of_neg (hw 4) hneg.2
      have hK3 : phase.secondKind.eval (lam 3) < 0 :=
        neg_of_mul_neg_right hK3prod (mul_pos hH hc3).le
      have hK4 : 0 < phase.secondKind.eval (lam 4) :=
        pos_of_mul_neg_right hK4prod (mul_neg_of_pos_of_neg hH hc4).le
      exact polynomial_exists_root_Ioo_of_eval_neg_pos hord.2.2.2.1 hK3 hK4
  obtain ⟨rho, hrho, hKrho⟩ := hroot12
  obtain ⟨sigma, hsigma, hKsigma⟩ := hroot34
  have hrs : rho ≠ sigma := by
    exact ne_of_lt (lt_trans hrho.2 (lt_trans hord.2.2.1 hsigma.1))
  have hKfactor : phase.secondKind =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma) :=
    monicQuadratic_eq_of_returnedRootPair phase.secondKind_monic
      ⟨hKrho, hKsigma, hrs⟩
  have hK0 : 0 < phase.secondKind.eval (lam 0) := by
    rw [hKfactor]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact mul_pos_of_neg_of_neg
      (sub_neg.mpr (lt_trans hord.1 hrho.1))
      (sub_neg.mpr
        (lt_trans (lt_trans (lt_trans hord.1 hord.2.1) hord.2.2.1) hsigma.1))
  have hK1 : 0 < phase.secondKind.eval (lam 1) := by
    rw [hKfactor]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hrho.1)
      (sub_neg.mpr
        (lt_trans (lt_trans hord.2.1 hord.2.2.1) hsigma.1))
  have hK2 : phase.secondKind.eval (lam 2) < 0 := by
    rw [hKfactor]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hrho.2)
      (sub_neg.mpr (lt_trans hord.2.2.1 hsigma.1))
  have hK3 : phase.secondKind.eval (lam 3) < 0 := by
    rw [hKfactor]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact mul_neg_of_pos_of_neg
      (sub_pos.mpr (lt_trans hrho.2 hord.2.2.1))
      (sub_neg.mpr hsigma.1)
  have hK4 : 0 < phase.secondKind.eval (lam 4) := by
    rw [hKfactor]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact mul_pos
      (sub_pos.mpr (lt_trans (lt_trans hrho.2 hord.2.2.1) hord.2.2.2.1))
      (sub_pos.mpr hsigma.2)
  have hK5 : 0 < phase.secondKind.eval (lam 5) := by
    rw [hKfactor]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact mul_pos
      (sub_pos.mpr
        (lt_trans (lt_trans (lt_trans hrho.2 hord.2.2.1) hord.2.2.2.1)
          hord.2.2.2.2))
      (sub_pos.mpr (lt_trans hsigma.2 hord.2.2.2.2))
  have hc0 := sixNodeNodalWeight_zero_neg hord
  have hc5 := sixNodeNodalWeight_five_pos hord
  have hP0prod : phase.weight 0 * phase.cubic.eval (lam 0) < 0 := by
    rw [phase.recovery 0]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hH hc0) hK0
  have hP1prod : 0 < phase.weight 1 * phase.cubic.eval (lam 1) := by
    rw [phase.recovery 1]
    exact mul_pos (mul_pos hH hc1) hK1
  have hP2prod : 0 < phase.weight 2 * phase.cubic.eval (lam 2) := by
    rw [phase.recovery 2]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hH hc2) hK2
  have hP3prod : phase.weight 3 * phase.cubic.eval (lam 3) < 0 := by
    rw [phase.recovery 3]
    exact mul_neg_of_pos_of_neg (mul_pos hH hc3) hK3
  have hP4prod : phase.weight 4 * phase.cubic.eval (lam 4) < 0 := by
    rw [phase.recovery 4]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hH hc4) hK4
  have hP5prod : 0 < phase.weight 5 * phase.cubic.eval (lam 5) := by
    rw [phase.recovery 5]
    exact mul_pos (mul_pos hH hc5) hK5
  exact ⟨neg_of_mul_neg_right hP0prod (hw 0).le,
    pos_of_mul_pos_right hP1prod (hw 1).le,
    pos_of_mul_pos_right hP2prod (hw 2).le,
    neg_of_mul_neg_right hP3prod (hw 3).le,
    neg_of_mul_neg_right hP4prod (hw 4).le,
    pos_of_mul_pos_right hP5prod (hw 5).le⟩

/-- Both cubics of a positive recovered fixed pair have the fixed-sheet
nodal sign pattern.  No interlacing hypothesis is used. -/
theorem positiveSixNodeFixedPair_cubicSigns
    {lam : Fin 6 → ℝ}
    {phaseP phaseQ : SixNodeFactorPhase lam} {C : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hwP : ∀ i : Fin 6, 0 < phaseP.weight i)
    (hwQ : ∀ i : Fin 6, 0 < phaseQ.weight i)
    (hHP : 0 < phaseP.energy) (hHQ : 0 < phaseQ.energy)
    (hC : 0 < C)
    (hfixed : phaseP.cubic * phaseQ.cubic =
      sixNodeNodalPolynomial lam + Polynomial.C C) :
    SixNodeFixedSheetCubicSigns lam phaseP.cubic ∧
      SixNodeFixedSheetCubicSigns lam phaseQ.cubic := by
  refine ⟨phaseP.cubicSigns_of_positive_fixedSheet hord hwP hHP hC hfixed,
    phaseQ.cubicSigns_of_positive_fixedSheet (Q := phaseP.cubic)
      hord hwQ hHQ hC ?_⟩
  simpa [mul_comm] using hfixed

/-- Nodewise positive product data are an equivalent orbit way to
state the positively oriented fixed-pair condition. -/
theorem positiveSixNodeFixedPair_cubicSigns_of_product_at_nodes
    {lam : Fin 6 → ℝ}
    {phaseP phaseQ : SixNodeFactorPhase lam} {C : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hwP : ∀ i : Fin 6, 0 < phaseP.weight i)
    (hwQ : ∀ i : Fin 6, 0 < phaseQ.weight i)
    (hHP : 0 < phaseP.energy) (hHQ : 0 < phaseQ.energy)
    (hC : 0 < C)
    (hprod : ∀ i : Fin 6,
      phaseP.cubic.eval (lam i) * phaseQ.cubic.eval (lam i) = C) :
    SixNodeFixedSheetCubicSigns lam phaseP.cubic ∧
      SixNodeFixedSheetCubicSigns lam phaseQ.cubic := by
  have hfixed := sixNode_fixedSheet_of_product_at_nodes hord.injective
    phaseP.cubic_monic phaseQ.cubic_monic hprod
  exact positiveSixNodeFixedPair_cubicSigns hord hwP hwQ hHP hHQ hC hfixed

/-- Canonical fixed-pair form: positivity of both phase energies and of the
stored phase weights follows from the canonical phase relations. -/
theorem positiveCanonicalSixNodeFixedPair_cubicSigns
    {lam wP wQ : Fin 6 → ℝ}
    {phaseP phaseQ : SixNodeFactorPhase lam} {C : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hwP : ∀ i : Fin 6, 0 < wP i)
    (hwQ : ∀ i : Fin 6, 0 < wQ i)
    (hphaseP : IsSixNodeCanonicalFactorPhase lam wP phaseP)
    (hphaseQ : IsSixNodeCanonicalFactorPhase lam wQ phaseQ)
    (hC : 0 < C)
    (hfixed : phaseP.cubic * phaseQ.cubic =
      sixNodeNodalPolynomial lam + Polynomial.C C) :
    SixNodeFixedSheetCubicSigns lam phaseP.cubic ∧
      SixNodeFixedSheetCubicSigns lam phaseQ.cubic := by
  have hwPhaseP : ∀ i : Fin 6, 0 < phaseP.weight i := by
    intro i
    rw [hphaseP.weight_eq]
    exact hwP i
  have hwPhaseQ : ∀ i : Fin 6, 0 < phaseQ.weight i := by
    intro i
    rw [hphaseQ.weight_eq]
    exact hwQ i
  have hHP : 0 < phaseP.energy := by
    rw [hphaseP.energy_eq]
    exact sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hwP
  have hHQ : 0 < phaseQ.energy := by
    rw [hphaseQ.energy_eq]
    exact sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hwQ
  exact positiveSixNodeFixedPair_cubicSigns
    hord hwPhaseP hwPhaseQ hHP hHQ hC hfixed

/-- Canonical fixed-pair form using the common positive nodal product rather
than the already-interpolated fixed-sheet identity. -/
theorem positiveCanonicalSixNodeFixedPair_cubicSigns_of_product_at_nodes
    {lam wP wQ : Fin 6 → ℝ}
    {phaseP phaseQ : SixNodeFactorPhase lam} {C : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hwP : ∀ i : Fin 6, 0 < wP i)
    (hwQ : ∀ i : Fin 6, 0 < wQ i)
    (hphaseP : IsSixNodeCanonicalFactorPhase lam wP phaseP)
    (hphaseQ : IsSixNodeCanonicalFactorPhase lam wQ phaseQ)
    (hC : 0 < C)
    (hprod : ∀ i : Fin 6,
      phaseP.cubic.eval (lam i) * phaseQ.cubic.eval (lam i) = C) :
    SixNodeFixedSheetCubicSigns lam phaseP.cubic ∧
      SixNodeFixedSheetCubicSigns lam phaseQ.cubic := by
  apply positiveCanonicalSixNodeFixedPair_cubicSigns
    hord hwP hwQ hphaseP hphaseQ hC
  exact sixNode_fixedSheet_of_product_at_nodes hord.injective
    phaseP.cubic_monic phaseQ.cubic_monic hprod

end

end ProofProject
