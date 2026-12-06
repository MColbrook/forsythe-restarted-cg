module

public import ProofProject.SixNodeFixedCycleSigns

@[expose] public section


/-!
# Cubic signs at boundary points of a positive six-node fixed sheet

The positive fixed-sheet sign theorem is extended to nonnegative recovered
weights.  A vanishing weight can place one of the two second-kind roots at a
rectangle endpoint, so the proof first obtains a closed root rectangle.  The
positive fixed-sheet identity then transports the sign across the paired
nodes when the recovery identity degenerates at that endpoint.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

/-- A nonnegative recovered six-node phase on the closure of the positively
oriented fixed sheet has the same strict cubic signs as an interior phase.
No phase weight is assumed strictly positive. -/
theorem SixNodeFactorPhase.cubicSigns_of_nonnegative_fixedSheet
    {lam : Fin 6 → ℝ} {phase : SixNodeFactorPhase lam}
    {Q : ℝ[X]} {C : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hw : ∀ i : Fin 6, 0 ≤ phase.weight i)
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
  have hc0 := sixNodeNodalWeight_zero_neg hord
  have hc1 := sixNodeNodalWeight_one_pos hord
  have hc2 := sixNodeNodalWeight_two_neg hord
  have hc3 := sixNodeNodalWeight_three_pos hord
  have hc4 := sixNodeNodalWeight_four_neg hord
  have hc5 := sixNodeNodalWeight_five_pos hord
  have hroot12 : ∃ rho ∈ Icc (lam 1) (lam 2),
      phase.secondKind.eval rho = 0 := by
    rcases mul_pos_iff.mp hP12 with hpos | hneg
    · have hK1prod : 0 ≤ phase.energy * sixNodeNodalWeight lam 1 *
          phase.secondKind.eval (lam 1) := by
        rw [← phase.recovery 1]
        exact mul_nonneg (hw 1) hpos.1.le
      have hK2prod : 0 ≤ phase.energy * sixNodeNodalWeight lam 2 *
          phase.secondKind.eval (lam 2) := by
        rw [← phase.recovery 2]
        exact mul_nonneg (hw 2) hpos.2.le
      have hK1 : 0 ≤ phase.secondKind.eval (lam 1) :=
        nonneg_of_mul_nonneg_right hK1prod (mul_pos hH hc1)
      have hK2 : phase.secondKind.eval (lam 2) ≤ 0 :=
        nonpos_of_mul_nonneg_right hK2prod
          (mul_neg_of_pos_of_neg hH hc2)
      exact polynomial_exists_root_Icc_of_eval_nonneg_nonpos
        hord.2.1.le hK1 hK2
    · have hK1prod : phase.energy * sixNodeNodalWeight lam 1 *
          phase.secondKind.eval (lam 1) ≤ 0 := by
        rw [← phase.recovery 1]
        exact mul_nonpos_of_nonneg_of_nonpos (hw 1) hneg.1.le
      have hK2prod : phase.energy * sixNodeNodalWeight lam 2 *
          phase.secondKind.eval (lam 2) ≤ 0 := by
        rw [← phase.recovery 2]
        exact mul_nonpos_of_nonneg_of_nonpos (hw 2) hneg.2.le
      have hK1 : phase.secondKind.eval (lam 1) ≤ 0 :=
        nonpos_of_mul_nonpos_right hK1prod (mul_pos hH hc1)
      have hK2 : 0 ≤ phase.secondKind.eval (lam 2) :=
        nonneg_of_mul_nonpos_right hK2prod
          (mul_neg_of_pos_of_neg hH hc2)
      exact polynomial_exists_root_Icc_of_eval_nonpos_nonneg
        hord.2.1.le hK1 hK2
  have hroot34 : ∃ sigma ∈ Icc (lam 3) (lam 4),
      phase.secondKind.eval sigma = 0 := by
    rcases mul_pos_iff.mp hP34 with hpos | hneg
    · have hK3prod : 0 ≤ phase.energy * sixNodeNodalWeight lam 3 *
          phase.secondKind.eval (lam 3) := by
        rw [← phase.recovery 3]
        exact mul_nonneg (hw 3) hpos.1.le
      have hK4prod : 0 ≤ phase.energy * sixNodeNodalWeight lam 4 *
          phase.secondKind.eval (lam 4) := by
        rw [← phase.recovery 4]
        exact mul_nonneg (hw 4) hpos.2.le
      have hK3 : 0 ≤ phase.secondKind.eval (lam 3) :=
        nonneg_of_mul_nonneg_right hK3prod (mul_pos hH hc3)
      have hK4 : phase.secondKind.eval (lam 4) ≤ 0 :=
        nonpos_of_mul_nonneg_right hK4prod
          (mul_neg_of_pos_of_neg hH hc4)
      exact polynomial_exists_root_Icc_of_eval_nonneg_nonpos
        hord.2.2.2.1.le hK3 hK4
    · have hK3prod : phase.energy * sixNodeNodalWeight lam 3 *
          phase.secondKind.eval (lam 3) ≤ 0 := by
        rw [← phase.recovery 3]
        exact mul_nonpos_of_nonneg_of_nonpos (hw 3) hneg.1.le
      have hK4prod : phase.energy * sixNodeNodalWeight lam 4 *
          phase.secondKind.eval (lam 4) ≤ 0 := by
        rw [← phase.recovery 4]
        exact mul_nonpos_of_nonneg_of_nonpos (hw 4) hneg.2.le
      have hK3 : phase.secondKind.eval (lam 3) ≤ 0 :=
        nonpos_of_mul_nonpos_right hK3prod (mul_pos hH hc3)
      have hK4 : 0 ≤ phase.secondKind.eval (lam 4) :=
        nonneg_of_mul_nonpos_right hK4prod
          (mul_neg_of_pos_of_neg hH hc4)
      exact polynomial_exists_root_Icc_of_eval_nonpos_nonneg
        hord.2.2.2.1.le hK3 hK4
  obtain ⟨rho, hrho, hKrho⟩ := hroot12
  obtain ⟨sigma, hsigma, hKsigma⟩ := hroot34
  have hrs : rho ≠ sigma := by
    exact ne_of_lt
      (lt_of_le_of_lt hrho.2 (lt_of_lt_of_le hord.2.2.1 hsigma.1))
  have hKfactor : phase.secondKind =
      (X - Polynomial.C rho) * (X - Polynomial.C sigma) :=
    monicQuadratic_eq_of_returnedRootPair phase.secondKind_monic
      ⟨hKrho, hKsigma, hrs⟩
  have hK0 : 0 < phase.secondKind.eval (lam 0) := by
    rw [hKfactor]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact mul_pos_of_neg_of_neg
      (sub_neg.mpr (lt_of_lt_of_le hord.1 hrho.1))
      (sub_neg.mpr
        (lt_of_lt_of_le
          (lt_trans (lt_trans hord.1 hord.2.1) hord.2.2.1) hsigma.1))
  have hK5 : 0 < phase.secondKind.eval (lam 5) := by
    rw [hKfactor]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact mul_pos
      (sub_pos.mpr
        (lt_of_le_of_lt hrho.2
          (lt_trans (lt_trans hord.2.2.1 hord.2.2.2.1) hord.2.2.2.2)))
      (sub_pos.mpr (lt_of_le_of_lt hsigma.2 hord.2.2.2.2))
  have hP0prod : phase.weight 0 * phase.cubic.eval (lam 0) < 0 := by
    rw [phase.recovery 0]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hH hc0) hK0
  have hP5prod : 0 < phase.weight 5 * phase.cubic.eval (lam 5) := by
    rw [phase.recovery 5]
    exact mul_pos (mul_pos hH hc5) hK5
  have hP0 : phase.cubic.eval (lam 0) < 0 :=
    neg_of_mul_neg_right hP0prod (hw 0)
  have hP5 : 0 < phase.cubic.eval (lam 5) :=
    pos_of_mul_pos_right hP5prod (hw 5)
  have hP1or2 : 0 < phase.cubic.eval (lam 1) ∨
      0 < phase.cubic.eval (lam 2) := by
    by_cases hrho1 : rho = lam 1
    · have hrho2 : rho < lam 2 := by simpa [hrho1] using hord.2.1
      have hsigma2 : lam 2 < sigma :=
        lt_of_lt_of_le hord.2.2.1 hsigma.1
      have hK2 : phase.secondKind.eval (lam 2) < 0 := by
        rw [hKfactor]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hrho2)
          (sub_neg.mpr hsigma2)
      have hP2prod : 0 < phase.weight 2 * phase.cubic.eval (lam 2) := by
        rw [phase.recovery 2]
        exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hH hc2) hK2
      exact Or.inr (pos_of_mul_pos_right hP2prod (hw 2))
    · have h1rho : lam 1 < rho := lt_of_le_of_ne hrho.1 (Ne.symm hrho1)
      have h1sigma : lam 1 < sigma :=
        lt_of_lt_of_le (lt_trans hord.2.1 hord.2.2.1) hsigma.1
      have hK1 : 0 < phase.secondKind.eval (lam 1) := by
        rw [hKfactor]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        exact mul_pos_of_neg_of_neg (sub_neg.mpr h1rho)
          (sub_neg.mpr h1sigma)
      have hP1prod : 0 < phase.weight 1 * phase.cubic.eval (lam 1) := by
        rw [phase.recovery 1]
        exact mul_pos (mul_pos hH hc1) hK1
      exact Or.inl (pos_of_mul_pos_right hP1prod (hw 1))
  have hP1 : 0 < phase.cubic.eval (lam 1) := by
    rcases hP1or2 with h1 | h2
    · exact h1
    · exact pos_of_mul_pos_left hP12 h2.le
  have hP2 : 0 < phase.cubic.eval (lam 2) :=
    pos_of_mul_pos_right hP12 hP1.le
  have hP3or4 : phase.cubic.eval (lam 3) < 0 ∨
      phase.cubic.eval (lam 4) < 0 := by
    by_cases hsigma3 : sigma = lam 3
    · have hsigma4 : sigma < lam 4 := by simpa [hsigma3] using hord.2.2.2.1
      have hrho4 : rho < lam 4 :=
        lt_of_le_of_lt hrho.2 (lt_trans hord.2.2.1 hord.2.2.2.1)
      have hK4 : 0 < phase.secondKind.eval (lam 4) := by
        rw [hKfactor]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        exact mul_pos (sub_pos.mpr hrho4) (sub_pos.mpr hsigma4)
      have hP4prod : phase.weight 4 * phase.cubic.eval (lam 4) < 0 := by
        rw [phase.recovery 4]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hH hc4) hK4
      exact Or.inr (neg_of_mul_neg_right hP4prod (hw 4))
    · have h3sigma : lam 3 < sigma :=
        lt_of_le_of_ne hsigma.1 (Ne.symm hsigma3)
      have hrho3 : rho < lam 3 :=
        lt_of_le_of_lt hrho.2 hord.2.2.1
      have hK3 : phase.secondKind.eval (lam 3) < 0 := by
        rw [hKfactor]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hrho3)
          (sub_neg.mpr h3sigma)
      have hP3prod : phase.weight 3 * phase.cubic.eval (lam 3) < 0 := by
        rw [phase.recovery 3]
        exact mul_neg_of_pos_of_neg (mul_pos hH hc3) hK3
      exact Or.inl (neg_of_mul_neg_right hP3prod (hw 3))
  have hP3 : phase.cubic.eval (lam 3) < 0 := by
    rcases hP3or4 with h3 | h4
    · exact h3
    · exact neg_of_mul_pos_left hP34 h4.le
  have hP4 : phase.cubic.eval (lam 4) < 0 :=
    neg_of_mul_pos_right hP34 hP3.le
  exact ⟨hP0, hP1, hP2, hP3, hP4, hP5⟩

end

end ProofProject
