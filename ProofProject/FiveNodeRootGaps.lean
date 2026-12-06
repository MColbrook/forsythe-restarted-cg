module

public import ProofProject.FiveNodeSecondKindBridge

@[expose] public section


/-!
# Root gaps forced by positive five-node recovery

Strict node order fixes the alternating signs of the five nodal weights.
Together with the positive recovery formula this fixes all five endpoint
signs of the recovered monic cubic.  The intermediate value theorem and the
degree-three leading coefficient then give its exact three-factor root-gap
pattern.

This is the full elementary part of the root-location argument.  Locating
`alpha` between the appropriate adjacent cubic roots remains the strict
Jacobi-minor/second-kind interlacing theorem.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

theorem fiveNodeNodalWeight_zero_pos
    {lam : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam) :
    0 < fiveNodeNodalWeight lam 0 := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hs : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide
  simp [fiveNodeNodalWeight, Lagrange.nodalWeight, hs]
  have h02 : lam 0 < lam 2 := lt_trans h01 h12
  have h03 : lam 0 < lam 3 := lt_trans h02 h23
  have h04 : lam 0 < lam 4 := lt_trans h03 h34
  have hn4 : (lam 0 - lam 4)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h04)
  have hn3 : (lam 0 - lam 3)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h03)
  have hn2 : (lam 0 - lam 2)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h02)
  have hn1 : (lam 0 - lam 1)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h01)
  exact mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hn4 hn3) hn2) hn1

theorem fiveNodeNodalWeight_one_neg
    {lam : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam) :
    fiveNodeNodalWeight lam 1 < 0 := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hs : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
  simp [fiveNodeNodalWeight, Lagrange.nodalWeight, hs]
  have h13 : lam 1 < lam 3 := lt_trans h12 h23
  have h14 : lam 1 < lam 4 := lt_trans h13 h34
  have hn4 : (lam 1 - lam 4)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h14)
  have hn3 : (lam 1 - lam 3)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h13)
  have hn2 : (lam 1 - lam 2)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h12)
  have hp0 : 0 < (lam 1 - lam 0)⁻¹ := inv_pos.mpr (sub_pos.mpr h01)
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hn4 hn3) hn2) hp0

theorem fiveNodeNodalWeight_two_pos
    {lam : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam) :
    0 < fiveNodeNodalWeight lam 2 := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hs : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
  simp [fiveNodeNodalWeight, Lagrange.nodalWeight, hs]
  have h20 : lam 0 < lam 2 := lt_trans h01 h12
  have h24 : lam 2 < lam 4 := lt_trans h23 h34
  have hn4 : (lam 2 - lam 4)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h24)
  have hn3 : (lam 2 - lam 3)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h23)
  have hp1 : 0 < (lam 2 - lam 1)⁻¹ := inv_pos.mpr (sub_pos.mpr h12)
  have hp0 : 0 < (lam 2 - lam 0)⁻¹ := inv_pos.mpr (sub_pos.mpr h20)
  exact mul_pos (mul_pos (mul_pos_of_neg_of_neg hn4 hn3) hp1) hp0

theorem fiveNodeNodalWeight_three_neg
    {lam : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam) :
    fiveNodeNodalWeight lam 3 < 0 := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hs : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
  simp [fiveNodeNodalWeight, Lagrange.nodalWeight, hs]
  have h31 : lam 1 < lam 3 := lt_trans h12 h23
  have h30 : lam 0 < lam 3 := lt_trans h01 h31
  have hn4 : (lam 3 - lam 4)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h34)
  have hp2 : 0 < (lam 3 - lam 2)⁻¹ := inv_pos.mpr (sub_pos.mpr h23)
  have hp1 : 0 < (lam 3 - lam 1)⁻¹ := inv_pos.mpr (sub_pos.mpr h31)
  have hp0 : 0 < (lam 3 - lam 0)⁻¹ := inv_pos.mpr (sub_pos.mpr h30)
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn4 hp2) hp1) hp0

theorem fiveNodeNodalWeight_four_pos
    {lam : Fin 5 → ℝ} (hord : FiveNodeStrictOrder lam) :
    0 < fiveNodeNodalWeight lam 4 := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hs : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
  simp [fiveNodeNodalWeight, Lagrange.nodalWeight, hs]
  have h42 : lam 2 < lam 4 := lt_trans h23 h34
  have h41 : lam 1 < lam 4 := lt_trans h12 h42
  have h40 : lam 0 < lam 4 := lt_trans h01 h41
  have hp3 : 0 < (lam 4 - lam 3)⁻¹ := inv_pos.mpr (sub_pos.mpr h34)
  have hp2 : 0 < (lam 4 - lam 2)⁻¹ := inv_pos.mpr (sub_pos.mpr h42)
  have hp1 : 0 < (lam 4 - lam 1)⁻¹ := inv_pos.mpr (sub_pos.mpr h41)
  have hp0 : 0 < (lam 4 - lam 0)⁻¹ := inv_pos.mpr (sub_pos.mpr h40)
  exact mul_pos (mul_pos (mul_pos hp3 hp2) hp1) hp0

/-- Endpoint signs forced by a positive lower-pivot recovery. -/
theorem recoveredCubic_signs_lower
    {lam w : Fin 5 → ℝ} {theta : ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
    (htheta : theta ∈ Ioo (lam 1) (lam 2))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    P.eval (lam 0) < 0 ∧ 0 < P.eval (lam 1) ∧
      0 < P.eval (lam 2) ∧ P.eval (lam 3) < 0 ∧ 0 < P.eval (lam 4) := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hc0 := fiveNodeNodalWeight_zero_pos ⟨h01, h12, h23, h34⟩
  have hc1 := fiveNodeNodalWeight_one_neg ⟨h01, h12, h23, h34⟩
  have hc2 := fiveNodeNodalWeight_two_pos ⟨h01, h12, h23, h34⟩
  have hc3 := fiveNodeNodalWeight_three_neg ⟨h01, h12, h23, h34⟩
  have hc4 := fiveNodeNodalWeight_four_pos ⟨h01, h12, h23, h34⟩
  have hx0 : lam 0 - theta < 0 :=
    sub_neg.mpr (lt_trans h01 htheta.1)
  have hx1 : lam 1 - theta < 0 := sub_neg.mpr htheta.1
  have hx2 : 0 < lam 2 - theta := sub_pos.mpr htheta.2
  have hx3 : 0 < lam 3 - theta := sub_pos.mpr (lt_trans htheta.2 h23)
  have hx4 : 0 < lam 4 - theta :=
    sub_pos.mpr (lt_trans (lt_trans htheta.2 h23) h34)
  have hw0 := hw 0
  have hw1 := hw 1
  have hw2 := hw 2
  have hw3 := hw 3
  have hw4 := hw 4
  rw [hrec 0] at hw0
  rw [hrec 1] at hw1
  rw [hrec 2] at hw2
  rw [hrec 3] at hw3
  rw [hrec 4] at hw4
  exact ⟨neg_of_mul_pos_right hw0 (mul_neg_of_pos_of_neg hc0 hx0).le,
    pos_of_mul_pos_right hw1 (mul_pos_of_neg_of_neg hc1 hx1).le,
    pos_of_mul_pos_right hw2 (mul_pos hc2 hx2).le,
    neg_of_mul_pos_right hw3 (mul_neg_of_neg_of_pos hc3 hx3).le,
    pos_of_mul_pos_right hw4 (mul_pos hc4 hx4).le⟩

/-- Endpoint signs forced by a positive upper-pivot recovery. -/
theorem recoveredCubic_signs_upper
    {lam w : Fin 5 → ℝ} {theta : ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
    (htheta : theta ∈ Ioo (lam 2) (lam 3))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    P.eval (lam 0) < 0 ∧ 0 < P.eval (lam 1) ∧
      P.eval (lam 2) < 0 ∧ P.eval (lam 3) < 0 ∧ 0 < P.eval (lam 4) := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hc0 := fiveNodeNodalWeight_zero_pos ⟨h01, h12, h23, h34⟩
  have hc1 := fiveNodeNodalWeight_one_neg ⟨h01, h12, h23, h34⟩
  have hc2 := fiveNodeNodalWeight_two_pos ⟨h01, h12, h23, h34⟩
  have hc3 := fiveNodeNodalWeight_three_neg ⟨h01, h12, h23, h34⟩
  have hc4 := fiveNodeNodalWeight_four_pos ⟨h01, h12, h23, h34⟩
  have hx0 : lam 0 - theta < 0 :=
    sub_neg.mpr (lt_trans (lt_trans h01 h12) htheta.1)
  have hx1 : lam 1 - theta < 0 := sub_neg.mpr (lt_trans h12 htheta.1)
  have hx2 : lam 2 - theta < 0 := sub_neg.mpr htheta.1
  have hx3 : 0 < lam 3 - theta := sub_pos.mpr htheta.2
  have hx4 : 0 < lam 4 - theta := sub_pos.mpr (lt_trans htheta.2 h34)
  have hw0 := hw 0
  have hw1 := hw 1
  have hw2 := hw 2
  have hw3 := hw 3
  have hw4 := hw 4
  rw [hrec 0] at hw0
  rw [hrec 1] at hw1
  rw [hrec 2] at hw2
  rw [hrec 3] at hw3
  rw [hrec 4] at hw4
  exact ⟨neg_of_mul_pos_right hw0 (mul_neg_of_pos_of_neg hc0 hx0).le,
    pos_of_mul_pos_right hw1 (mul_pos_of_neg_of_neg hc1 hx1).le,
    neg_of_mul_pos_right hw2 (mul_neg_of_pos_of_neg hc2 hx2).le,
    neg_of_mul_pos_right hw3 (mul_neg_of_neg_of_pos hc3 hx3).le,
    pos_of_mul_pos_right hw4 (mul_pos hc4 hx4).le⟩

theorem polynomial_exists_root_Ioo_of_eval_neg_pos
    {P : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : P.eval a < 0) (hb : 0 < P.eval b) :
    ∃ x ∈ Ioo a b, P.eval x = 0 := by
  have hz : (0 : ℝ) ∈ Icc (P.eval a) (P.eval b) := ⟨ha.le, hb.le⟩
  obtain ⟨x, hx, hxeval⟩ :=
    intermediate_value_Icc hab.le P.continuous.continuousOn hz
  have hxa : a < x := by
    rcases lt_or_eq_of_le hx.1 with hlt | heq
    · exact hlt
    · subst x
      linarith
  have hxb : x < b := by
    rcases lt_or_eq_of_le hx.2 with hlt | heq
    · exact hlt
    · subst x
      linarith
  exact ⟨x, ⟨hxa, hxb⟩, hxeval⟩

theorem polynomial_exists_root_Ioo_of_eval_pos_neg
    {P : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : 0 < P.eval a) (hb : P.eval b < 0) :
    ∃ x ∈ Ioo a b, P.eval x = 0 := by
  have hz : (0 : ℝ) ∈ Icc (P.eval b) (P.eval a) := ⟨hb.le, ha.le⟩
  obtain ⟨x, hx, hxeval⟩ :=
    intermediate_value_Icc' hab.le P.continuous.continuousOn hz
  have hxa : a < x := by
    rcases lt_or_eq_of_le hx.1 with hlt | heq
    · exact hlt
    · subst x
      linarith
  have hxb : x < b := by
    rcases lt_or_eq_of_le hx.2 with hlt | heq
    · exact hlt
    · subst x
      linarith
  exact ⟨x, ⟨hxa, hxb⟩, hxeval⟩

/-- A monic cubic with three ordered real roots is their monic factor
product. -/
theorem monicCubic_eq_three_factors
    {P : ℝ[X]} (hP : P.IsMonicOfDegree 3)
    {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (ha : P.eval a = 0) (hb : P.eval b = 0) (hc : P.eval c = 0) :
    P = (X - C a) * (X - C b) * (X - C c) := by
  let R : ℝ[X] := (X - C a) * (X - C b) * (X - C c)
  have hR : R.IsMonicOfDegree 3 := by
    dsimp [R]
    simpa using ((isMonicOfDegree_X_sub_one a).mul
      (isMonicOfDegree_X_sub_one b)).mul (isMonicOfDegree_X_sub_one c)
  let s : Finset ℝ := {a, b, c}
  have hac : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have hs : s.card = 3 := by
    simp [s, ne_of_lt hab, ne_of_lt hbc, hac]
  apply Polynomial.eq_of_degree_le_of_eval_finset_eq s
  · rw [degree_eq_natDegree hP.monic.ne_zero, hP.natDegree_eq, hs]
  · rw [degree_eq_natDegree hP.monic.ne_zero, hP.natDegree_eq,
      degree_eq_natDegree hR.monic.ne_zero, hR.natDegree_eq]
  · rw [hP.monic.leadingCoeff, hR.monic.leadingCoeff]
  · intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp [R, ha]
    · simp [R, hb]
    · simp [R, hc]

theorem monicCubic_lowerGapPattern_of_endpoint_signs
    {lam : Fin 5 → ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hP : P.IsMonicOfDegree 3)
    (hsign : P.eval (lam 0) < 0 ∧ 0 < P.eval (lam 1) ∧
      0 < P.eval (lam 2) ∧ P.eval (lam 3) < 0 ∧ 0 < P.eval (lam 4)) :
    FiveNodeCubicLowerGapPattern lam P := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  obtain ⟨a, ha, hPa⟩ :=
    polynomial_exists_root_Ioo_of_eval_neg_pos h01 hsign.1 hsign.2.1
  obtain ⟨b, hb, hPb⟩ :=
    polynomial_exists_root_Ioo_of_eval_pos_neg h23 hsign.2.2.1 hsign.2.2.2.1
  obtain ⟨c, hc, hPc⟩ :=
    polynomial_exists_root_Ioo_of_eval_neg_pos h34 hsign.2.2.2.1 hsign.2.2.2.2
  have hab : a < b := lt_trans ha.2 (lt_trans h12 hb.1)
  have hbc : b < c := lt_trans hb.2 hc.1
  exact ⟨a, b, c, monicCubic_eq_three_factors hP hab hbc hPa hPb hPc,
    ha, hb, hc⟩

theorem monicCubic_upperGapPattern_of_endpoint_signs
    {lam : Fin 5 → ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hP : P.IsMonicOfDegree 3)
    (hsign : P.eval (lam 0) < 0 ∧ 0 < P.eval (lam 1) ∧
      P.eval (lam 2) < 0 ∧ P.eval (lam 3) < 0 ∧ 0 < P.eval (lam 4)) :
    FiveNodeCubicUpperGapPattern lam P := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  obtain ⟨a, ha, hPa⟩ :=
    polynomial_exists_root_Ioo_of_eval_neg_pos h01 hsign.1 hsign.2.1
  obtain ⟨b, hb, hPb⟩ :=
    polynomial_exists_root_Ioo_of_eval_pos_neg h12 hsign.2.1 hsign.2.2.1
  obtain ⟨c, hc, hPc⟩ :=
    polynomial_exists_root_Ioo_of_eval_neg_pos h34 hsign.2.2.2.1 hsign.2.2.2.2
  have hab : a < b := lt_trans ha.2 hb.1
  have hbc : b < c := lt_trans hb.2 (lt_trans h23 hc.1)
  exact ⟨a, b, c, monicCubic_eq_three_factors hP hab hbc hPa hPb hPc,
    ha, hb, hc⟩

/-- Positive lower-pivot recovery forces precisely the lower cubic gap
pattern, with no interlacing assumption. -/
theorem recoveredCubic_lowerGapPattern
    {lam w : Fin 5 → ℝ} {theta : ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hP : P.IsMonicOfDegree 3)
    (hw : ∀ i, 0 < w i) (htheta : theta ∈ Ioo (lam 1) (lam 2))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    FiveNodeCubicLowerGapPattern lam P :=
  monicCubic_lowerGapPattern_of_endpoint_signs hord hP
    (recoveredCubic_signs_lower hord hw htheta hrec)

/-- Positive upper-pivot recovery forces precisely the upper cubic gap
pattern, with no interlacing assumption. -/
theorem recoveredCubic_upperGapPattern
    {lam w : Fin 5 → ℝ} {theta : ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hP : P.IsMonicOfDegree 3)
    (hw : ∀ i, 0 < w i) (htheta : theta ∈ Ioo (lam 2) (lam 3))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    FiveNodeCubicUpperGapPattern lam P :=
  monicCubic_upperGapPattern_of_endpoint_signs hord hP
    (recoveredCubic_signs_upper hord hw htheta hrec)

/-- Everything about a lower-branch positive fixed pair except the
spectral strict placement of `alpha` between the last two cubic roots. -/
theorem positiveFixedPair_lower_commonSecondKind_and_gapPatterns
    {lam wP wQ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hH : 0 < H) (hwP : ∀ i, 0 < wP i) (hwQ : ∀ i, 0 < wQ i)
    (htheta : theta ∈ Ioo (lam 1) (lam 2))
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrecP : ∀ i : Fin 5,
      wP i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i))
    (hrecQ : ∀ i : Fin 5,
      wQ i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    (fiveNodeSecondKindPolynomial lam wP P =
        (X - C theta) * (X - C alpha) ∧
      fiveNodeSecondKindPolynomial lam wQ Q =
        (X - C theta) * (X - C alpha)) ∧
      FiveNodeCubicLowerGapPattern lam P ∧
      FiveNodeCubicLowerGapPattern lam Q := by
  refine ⟨fiveNode_commonSecondKindPolynomial_eq hlam hP hQ hH hfactor
    hrecP hrecQ, ?_, ?_⟩
  · exact recoveredCubic_lowerGapPattern hord hP hwQ htheta hrecQ
  · exact recoveredCubic_lowerGapPattern hord hQ hwP htheta hrecP

/-- Everything about an upper-branch positive fixed pair except the
spectral strict placement of `alpha` between the first two cubic roots. -/
theorem positiveFixedPair_upper_commonSecondKind_and_gapPatterns
    {lam wP wQ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hH : 0 < H) (hwP : ∀ i, 0 < wP i) (hwQ : ∀ i, 0 < wQ i)
    (htheta : theta ∈ Ioo (lam 2) (lam 3))
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrecP : ∀ i : Fin 5,
      wP i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i))
    (hrecQ : ∀ i : Fin 5,
      wQ i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    (fiveNodeSecondKindPolynomial lam wP P =
        (X - C theta) * (X - C alpha) ∧
      fiveNodeSecondKindPolynomial lam wQ Q =
        (X - C theta) * (X - C alpha)) ∧
      FiveNodeCubicUpperGapPattern lam P ∧
      FiveNodeCubicUpperGapPattern lam Q := by
  refine ⟨fiveNode_commonSecondKindPolynomial_eq hlam hP hQ hH hfactor
    hrecP hrecQ, ?_, ?_⟩
  · exact recoveredCubic_upperGapPattern hord hP hwQ htheta hrecQ
  · exact recoveredCubic_upperGapPattern hord hQ hwP htheta hrecP

end

end ProofProject
