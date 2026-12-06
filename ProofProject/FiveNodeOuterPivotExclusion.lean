module

public import ProofProject.FiveNodeGaussianInterlacingBridge

@[expose] public section


/-!
# Exclusion of the two outer five-node pivot gaps

The Gaussian `+,-,+` signs force the pivot root of the common quadratic to
lie strictly between the first and third roots of either retained cubic.
Positive recovery in an outer node gap puts all three cubic roots on the
other side of the pivot, giving an immediate contradiction.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

/-- The `+,-,+` sign pattern of `(X-theta)(X-alpha)` at three ordered points
forces `theta` strictly between the first and last points. -/
theorem pivot_between_extreme_of_commonQuadratic_signs
    {theta alpha a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hsign : 0 < (a - theta) * (a - alpha) ∧
      (b - theta) * (b - alpha) < 0 ∧
      0 < (c - theta) * (c - alpha)) :
    a < theta ∧ theta < c := by
  constructor
  · by_contra hnot
    have hta : theta ≤ a := le_of_not_gt hnot
    have haa : 0 < a - alpha :=
      pos_of_mul_pos_right hsign.1 (sub_nonneg.mpr hta)
    have htb : 0 < b - theta := sub_pos.mpr (lt_of_le_of_lt hta hab)
    have hba : 0 < b - alpha :=
      sub_pos.mpr (lt_trans (sub_pos.mp haa) hab)
    exact (not_lt_of_ge (mul_nonneg htb.le hba.le)) hsign.2.1
  · by_contra hnot
    have htc : c ≤ theta := le_of_not_gt hnot
    have hca : c - alpha < 0 :=
      neg_of_mul_pos_right hsign.2.2 (sub_nonpos.mpr htc)
    have hbt : b - theta < 0 := sub_neg.mpr (lt_of_lt_of_le hbc htc)
    have hba : b - alpha < 0 :=
      sub_neg.mpr (lt_trans hbc (sub_neg.mp hca))
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hbt.le hba.le))
      hsign.2.1

/-- Cubic root pattern when the pivot is in the first node gap. -/
def FiveNodeCubicFirstPivotGapPattern (lam : Fin 5 → ℝ) (P : ℝ[X]) : Prop :=
  ∃ a b c : ℝ,
    P = (X - C a) * (X - C b) * (X - C c) ∧
    a ∈ Ioo (lam 1) (lam 2) ∧
    b ∈ Ioo (lam 2) (lam 3) ∧
    c ∈ Ioo (lam 3) (lam 4)

/-- Cubic root pattern when the pivot is in the last node gap. -/
def FiveNodeCubicLastPivotGapPattern (lam : Fin 5 → ℝ) (P : ℝ[X]) : Prop :=
  ∃ a b c : ℝ,
    P = (X - C a) * (X - C b) * (X - C c) ∧
    a ∈ Ioo (lam 0) (lam 1) ∧
    b ∈ Ioo (lam 1) (lam 2) ∧
    c ∈ Ioo (lam 2) (lam 3)

/-- Endpoint signs forced when the pivot is in `(lam 0,lam 1)`. -/
theorem recoveredCubic_signs_firstPivotGap
    {lam w : Fin 5 → ℝ} {theta : ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
    (htheta : theta ∈ Ioo (lam 0) (lam 1))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    P.eval (lam 0) < 0 ∧ P.eval (lam 1) < 0 ∧
      0 < P.eval (lam 2) ∧ P.eval (lam 3) < 0 ∧
      0 < P.eval (lam 4) := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hc0 := fiveNodeNodalWeight_zero_pos ⟨h01, h12, h23, h34⟩
  have hc1 := fiveNodeNodalWeight_one_neg ⟨h01, h12, h23, h34⟩
  have hc2 := fiveNodeNodalWeight_two_pos ⟨h01, h12, h23, h34⟩
  have hc3 := fiveNodeNodalWeight_three_neg ⟨h01, h12, h23, h34⟩
  have hc4 := fiveNodeNodalWeight_four_pos ⟨h01, h12, h23, h34⟩
  have hx0 : lam 0 - theta < 0 := sub_neg.mpr htheta.1
  have hx1 : 0 < lam 1 - theta := sub_pos.mpr htheta.2
  have hx2 : 0 < lam 2 - theta := sub_pos.mpr (lt_trans htheta.2 h12)
  have hx3 : 0 < lam 3 - theta :=
    sub_pos.mpr (lt_trans (lt_trans htheta.2 h12) h23)
  have hx4 : 0 < lam 4 - theta :=
    sub_pos.mpr (lt_trans (lt_trans (lt_trans htheta.2 h12) h23) h34)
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
    neg_of_mul_pos_right hw1 (mul_neg_of_neg_of_pos hc1 hx1).le,
    pos_of_mul_pos_right hw2 (mul_pos hc2 hx2).le,
    neg_of_mul_pos_right hw3 (mul_neg_of_neg_of_pos hc3 hx3).le,
    pos_of_mul_pos_right hw4 (mul_pos hc4 hx4).le⟩

/-- Endpoint signs forced when the pivot is in `(lam 3,lam 4)`. -/
theorem recoveredCubic_signs_lastPivotGap
    {lam w : Fin 5 → ℝ} {theta : ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hw : ∀ i, 0 < w i)
    (htheta : theta ∈ Ioo (lam 3) (lam 4))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    P.eval (lam 0) < 0 ∧ 0 < P.eval (lam 1) ∧
      P.eval (lam 2) < 0 ∧ 0 < P.eval (lam 3) ∧
      0 < P.eval (lam 4) := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hc0 := fiveNodeNodalWeight_zero_pos ⟨h01, h12, h23, h34⟩
  have hc1 := fiveNodeNodalWeight_one_neg ⟨h01, h12, h23, h34⟩
  have hc2 := fiveNodeNodalWeight_two_pos ⟨h01, h12, h23, h34⟩
  have hc3 := fiveNodeNodalWeight_three_neg ⟨h01, h12, h23, h34⟩
  have hc4 := fiveNodeNodalWeight_four_pos ⟨h01, h12, h23, h34⟩
  have hx0 : lam 0 - theta < 0 :=
    sub_neg.mpr (lt_trans (lt_trans (lt_trans h01 h12) h23) htheta.1)
  have hx1 : lam 1 - theta < 0 :=
    sub_neg.mpr (lt_trans (lt_trans h12 h23) htheta.1)
  have hx2 : lam 2 - theta < 0 := sub_neg.mpr (lt_trans h23 htheta.1)
  have hx3 : lam 3 - theta < 0 := sub_neg.mpr htheta.1
  have hx4 : 0 < lam 4 - theta := sub_pos.mpr htheta.2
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
    pos_of_mul_pos_right hw3 (mul_pos_of_neg_of_neg hc3 hx3).le,
    pos_of_mul_pos_right hw4 (mul_pos hc4 hx4).le⟩

theorem recoveredCubic_firstPivotGapPattern
    {lam w : Fin 5 → ℝ} {theta : ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hP : P.IsMonicOfDegree 3)
    (hw : ∀ i, 0 < w i) (htheta : theta ∈ Ioo (lam 0) (lam 1))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    FiveNodeCubicFirstPivotGapPattern lam P := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hs := recoveredCubic_signs_firstPivotGap
    ⟨h01, h12, h23, h34⟩ hw htheta hrec
  obtain ⟨a, ha, hPa⟩ :=
    polynomial_exists_root_Ioo_of_eval_neg_pos h12 hs.2.1 hs.2.2.1
  obtain ⟨b, hb, hPb⟩ :=
    polynomial_exists_root_Ioo_of_eval_pos_neg h23 hs.2.2.1 hs.2.2.2.1
  obtain ⟨c, hc, hPc⟩ :=
    polynomial_exists_root_Ioo_of_eval_neg_pos h34 hs.2.2.2.1 hs.2.2.2.2
  have hab : a < b := lt_trans ha.2 hb.1
  have hbc : b < c := lt_trans hb.2 hc.1
  exact ⟨a, b, c, monicCubic_eq_three_factors hP hab hbc hPa hPb hPc,
    ha, hb, hc⟩

theorem recoveredCubic_lastPivotGapPattern
    {lam w : Fin 5 → ℝ} {theta : ℝ} {P : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hP : P.IsMonicOfDegree 3)
    (hw : ∀ i, 0 < w i) (htheta : theta ∈ Ioo (lam 3) (lam 4))
    (hrec : ∀ i : Fin 5,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    FiveNodeCubicLastPivotGapPattern lam P := by
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hs := recoveredCubic_signs_lastPivotGap
    ⟨h01, h12, h23, h34⟩ hw htheta hrec
  obtain ⟨a, ha, hPa⟩ :=
    polynomial_exists_root_Ioo_of_eval_neg_pos h01 hs.1 hs.2.1
  obtain ⟨b, hb, hPb⟩ :=
    polynomial_exists_root_Ioo_of_eval_pos_neg h12 hs.2.1 hs.2.2.1
  obtain ⟨c, hc, hPc⟩ :=
    polynomial_exists_root_Ioo_of_eval_neg_pos h23 hs.2.2.1 hs.2.2.2.1
  have hab : a < b := lt_trans ha.2 hb.1
  have hbc : b < c := lt_trans hb.2 hc.1
  exact ⟨a, b, c, monicCubic_eq_three_factors hP hab hbc hPa hPb hPc,
    ha, hb, hc⟩

/-- A positive completed fixed pair cannot have its common pivot in the
first spectral-node gap. -/
theorem positiveFixedPair_firstPivotGap_impossible
    {lam wP wQ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hP : P.IsMonicOfDegree 3)
    (hwP : ∀ i, 0 < wP i) (hwQ : ∀ i, 0 < wQ i)
    (htheta : theta ∈ Ioo (lam 0) (lam 1))
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrecP : ∀ i : Fin 5,
      wP i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i))
    (hrecQ : ∀ i : Fin 5,
      wQ i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    False := by
  rcases recoveredCubic_firstPivotGapPattern hord hP hwQ htheta hrecQ with
    ⟨a, b, c, hPfac, ha, hb, hc⟩
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hab : a < b := lt_trans ha.2 hb.1
  have hbc : b < c := lt_trans hb.2 hc.1
  have hanodes : ∀ i : Fin 5, a ≠ lam i := by
    intro i
    fin_cases i
    · exact ne_of_gt (lt_trans h01 ha.1)
    · exact ne_of_gt ha.1
    · exact ne_of_lt ha.2
    · exact ne_of_lt (lt_trans ha.2 h23)
    · exact ne_of_lt (lt_trans (lt_trans ha.2 h23) h34)
  have hbnodes : ∀ i : Fin 5, b ≠ lam i := by
    intro i
    fin_cases i
    · exact ne_of_gt (lt_trans (lt_trans h01 h12) hb.1)
    · exact ne_of_gt (lt_trans h12 hb.1)
    · exact ne_of_gt hb.1
    · exact ne_of_lt hb.2
    · exact ne_of_lt (lt_trans hb.2 h34)
  have hcnodes : ∀ i : Fin 5, c ≠ lam i := by
    intro i
    fin_cases i
    · exact ne_of_gt
        (lt_trans (lt_trans (lt_trans h01 h12) h23) hc.1)
    · exact ne_of_gt (lt_trans (lt_trans h12 h23) hc.1)
    · exact ne_of_gt (lt_trans h23 hc.1)
    · exact ne_of_gt hc.1
    · exact ne_of_lt hc.2
  have hsign := fiveNode_commonQuadratic_signs_at_three_cubic_roots
    hlam hwP hab hbc (0 : Fin 5) (lt_trans h01 ha.1)
    hanodes hbnodes hcnodes hPfac hfactor hrecP
  have hbetween := pivot_between_extreme_of_commonQuadratic_signs hab hbc hsign
  exact lt_asymm hbetween.1 (lt_trans htheta.2 ha.1)

/-- A positive completed fixed pair cannot have its common pivot in the
last spectral-node gap. -/
theorem positiveFixedPair_lastPivotGap_impossible
    {lam wP wQ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam) (hP : P.IsMonicOfDegree 3)
    (hwP : ∀ i, 0 < wP i) (hwQ : ∀ i, 0 < wQ i)
    (htheta : theta ∈ Ioo (lam 3) (lam 4))
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrecP : ∀ i : Fin 5,
      wP i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i))
    (hrecQ : ∀ i : Fin 5,
      wQ i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    False := by
  rcases recoveredCubic_lastPivotGapPattern hord hP hwQ htheta hrecQ with
    ⟨a, b, c, hPfac, ha, hb, hc⟩
  rcases hord with ⟨h01, h12, h23, h34⟩
  have hab : a < b := lt_trans ha.2 hb.1
  have hbc : b < c := lt_trans hb.2 hc.1
  have hanodes : ∀ i : Fin 5, a ≠ lam i := by
    intro i
    fin_cases i
    · exact ne_of_gt ha.1
    · exact ne_of_lt ha.2
    · exact ne_of_lt (lt_trans ha.2 h12)
    · exact ne_of_lt (lt_trans (lt_trans ha.2 h12) h23)
    · exact ne_of_lt (lt_trans (lt_trans (lt_trans ha.2 h12) h23) h34)
  have hbnodes : ∀ i : Fin 5, b ≠ lam i := by
    intro i
    fin_cases i
    · exact ne_of_gt (lt_trans h01 hb.1)
    · exact ne_of_gt hb.1
    · exact ne_of_lt hb.2
    · exact ne_of_lt (lt_trans hb.2 h23)
    · exact ne_of_lt (lt_trans (lt_trans hb.2 h23) h34)
  have hcnodes : ∀ i : Fin 5, c ≠ lam i := by
    intro i
    fin_cases i
    · exact ne_of_gt (lt_trans (lt_trans h01 h12) hc.1)
    · exact ne_of_gt (lt_trans h12 hc.1)
    · exact ne_of_gt hc.1
    · exact ne_of_lt hc.2
    · exact ne_of_lt (lt_trans hc.2 h34)
  have hsign := fiveNode_commonQuadratic_signs_at_three_cubic_roots
    hlam hwP hab hbc (0 : Fin 5) ha.1
    hanodes hbnodes hcnodes hPfac hfactor hrecP
  have hbetween := pivot_between_extreme_of_commonQuadratic_signs hab hbc hsign
  exact lt_asymm hbetween.2 (lt_trans hc.2 htheta.1)

/-- Full elementary five-node spectral bridge.  Once the pivot is known to
lie strictly between the extreme nodes and to avoid the nodes themselves,
the two outer gaps are impossible and one of the two central strict-
interlacing branches holds. -/
theorem positiveFixedPair_commonSecondKindInterlacing_of_pivot_interior
    {lam wP wQ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta alpha H : ℝ} {P Q : ℝ[X]}
    (hord : FiveNodeStrictOrder lam)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hH : 0 < H) (hwP : ∀ i, 0 < wP i) (hwQ : ∀ i, 0 < wQ i)
    (htheta : theta ∈ Ioo (lam 0) (lam 4))
    (htheta_nodes : ∀ i : Fin 5, theta ≠ lam i)
    (hfactor : P * Q - C H =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrecP : ∀ i : Fin 5,
      wP i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i))
    (hrecQ : ∀ i : Fin 5,
      wQ i = fiveNodeNodalWeight lam i * (lam i - theta) * P.eval (lam i)) :
    FiveNodeCommonSecondKindInterlacing lam theta alpha P Q := by
  by_cases htheta1 : theta < lam 1
  · exact False.elim (positiveFixedPair_firstPivotGap_impossible
      hlam hord hP hwP hwQ ⟨htheta.1, htheta1⟩ hfactor hrecP hrecQ)
  · have h1le : lam 1 ≤ theta := le_of_not_gt htheta1
    have h1 : lam 1 < theta :=
      lt_of_le_of_ne h1le (Ne.symm (htheta_nodes 1))
    by_cases htheta2 : theta < lam 2
    · exact positiveFixedPair_lower_commonSecondKindInterlacing
        hlam hord hP hQ hH hwP hwQ ⟨h1, htheta2⟩
        hfactor hrecP hrecQ
    · have h2le : lam 2 ≤ theta := le_of_not_gt htheta2
      have h2 : lam 2 < theta :=
        lt_of_le_of_ne h2le (Ne.symm (htheta_nodes 2))
      by_cases htheta3 : theta < lam 3
      · exact positiveFixedPair_upper_commonSecondKindInterlacing
          hlam hord hP hQ hH hwP hwQ ⟨h2, htheta3⟩
          hfactor hrecP hrecQ
      · have h3le : lam 3 ≤ theta := le_of_not_gt htheta3
        have h3 : lam 3 < theta :=
          lt_of_le_of_ne h3le (Ne.symm (htheta_nodes 3))
        exact False.elim (positiveFixedPair_lastPivotGap_impossible
          hlam hord hP hwP hwQ ⟨h3, htheta.2⟩ hfactor hrecP hrecQ)

end

end ProofProject
