module

public import ProofProject.SixNodeCanonicalFactorChain
public import ProofProject.FiveNodeRootGaps

@[expose] public section


/-!
# The six-node second-kind root rectangle

This module treats the sign argument in the cubic sign lemma. On six
strictly ordered nodes the Lagrange nodal weights have signs
`(-,+,-,+,-,+)`. A positive recovered phase whose cubic has the fixed-sheet
signs `(-,+,+,-,-,+)` therefore has second-kind signs
`(+,+,-,-,+,+)`. The intermediate value theorem and monicity then put the
two labelled roots in the zero-based intervals
`(lam 1, lam 2)` and `(lam 3, lam 4)`.

The fixed-sheet cubic sign pattern is kept as a named, explicit hypothesis.
It is the exact algebraic input asserted immediately before collision identities in the cubic sign lemma; deriving it from the global positive orthogonal fixed-cycle
geometry is logically separate from the recovery calculation proved here.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

/-- Strict order of six labelled real nodes, written without an order
structure on the label type. -/
def SixNodeStrictOrder (lam : Fin 6 → ℝ) : Prop :=
  lam 0 < lam 1 ∧ lam 1 < lam 2 ∧ lam 2 < lam 3 ∧
    lam 3 < lam 4 ∧ lam 4 < lam 5

theorem SixNodeStrictOrder.injective
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    Function.Injective lam := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have hmono : StrictMono lam := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · simpa using h01
    · simpa using h12
    · simpa using h23
    · simpa using h34
    · simpa using h45
  exact hmono.injective

theorem sixNodeNodalWeight_zero_neg
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    sixNodeNodalWeight lam 0 < 0 := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have hs : (Finset.univ.erase (0 : Fin 6)) = {1, 2, 3, 4, 5} := by decide
  simp [sixNodeNodalWeight, Lagrange.nodalWeight, hs]
  have h02 : lam 0 < lam 2 := lt_trans h01 h12
  have h03 : lam 0 < lam 3 := lt_trans h02 h23
  have h04 : lam 0 < lam 4 := lt_trans h03 h34
  have h05 : lam 0 < lam 5 := lt_trans h04 h45
  have hn5 : (lam 0 - lam 5)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h05)
  have hn4 : (lam 0 - lam 4)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h04)
  have hn3 : (lam 0 - lam 3)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h03)
  have hn2 : (lam 0 - lam 2)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h02)
  have hn1 : (lam 0 - lam 1)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h01)
  have hp54 := mul_pos_of_neg_of_neg hn5 hn4
  have hn543 := mul_neg_of_pos_of_neg hp54 hn3
  have hp5432 := mul_pos_of_neg_of_neg hn543 hn2
  exact mul_neg_of_pos_of_neg hp5432 hn1

theorem sixNodeNodalWeight_one_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    0 < sixNodeNodalWeight lam 1 := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have hs : (Finset.univ.erase (1 : Fin 6)) = {0, 2, 3, 4, 5} := by decide
  simp [sixNodeNodalWeight, Lagrange.nodalWeight, hs]
  have h13 : lam 1 < lam 3 := lt_trans h12 h23
  have h14 : lam 1 < lam 4 := lt_trans h13 h34
  have h15 : lam 1 < lam 5 := lt_trans h14 h45
  have hn5 : (lam 1 - lam 5)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h15)
  have hn4 : (lam 1 - lam 4)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h14)
  have hn3 : (lam 1 - lam 3)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h13)
  have hn2 : (lam 1 - lam 2)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h12)
  have hp0 : 0 < (lam 1 - lam 0)⁻¹ := inv_pos.mpr (sub_pos.mpr h01)
  have hp54 := mul_pos_of_neg_of_neg hn5 hn4
  have hn543 := mul_neg_of_pos_of_neg hp54 hn3
  have hp5432 := mul_pos_of_neg_of_neg hn543 hn2
  exact mul_pos hp5432 hp0

theorem sixNodeNodalWeight_two_neg
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    sixNodeNodalWeight lam 2 < 0 := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have hs : (Finset.univ.erase (2 : Fin 6)) = {0, 1, 3, 4, 5} := by decide
  simp [sixNodeNodalWeight, Lagrange.nodalWeight, hs]
  have h24 : lam 2 < lam 4 := lt_trans h23 h34
  have h25 : lam 2 < lam 5 := lt_trans h24 h45
  have h20 : lam 0 < lam 2 := lt_trans h01 h12
  have hn5 : (lam 2 - lam 5)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h25)
  have hn4 : (lam 2 - lam 4)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h24)
  have hn3 : (lam 2 - lam 3)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h23)
  have hp1 : 0 < (lam 2 - lam 1)⁻¹ := inv_pos.mpr (sub_pos.mpr h12)
  have hp0 : 0 < (lam 2 - lam 0)⁻¹ := inv_pos.mpr (sub_pos.mpr h20)
  have hp54 := mul_pos_of_neg_of_neg hn5 hn4
  have hn543 := mul_neg_of_pos_of_neg hp54 hn3
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn543 hp1) hp0

theorem sixNodeNodalWeight_three_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    0 < sixNodeNodalWeight lam 3 := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have hs : (Finset.univ.erase (3 : Fin 6)) = {0, 1, 2, 4, 5} := by decide
  simp [sixNodeNodalWeight, Lagrange.nodalWeight, hs]
  have h35 : lam 3 < lam 5 := lt_trans h34 h45
  have h31 : lam 1 < lam 3 := lt_trans h12 h23
  have h30 : lam 0 < lam 3 := lt_trans h01 h31
  have hn5 : (lam 3 - lam 5)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h35)
  have hn4 : (lam 3 - lam 4)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h34)
  have hp2 : 0 < (lam 3 - lam 2)⁻¹ := inv_pos.mpr (sub_pos.mpr h23)
  have hp1 : 0 < (lam 3 - lam 1)⁻¹ := inv_pos.mpr (sub_pos.mpr h31)
  have hp0 : 0 < (lam 3 - lam 0)⁻¹ := inv_pos.mpr (sub_pos.mpr h30)
  have hp54 := mul_pos_of_neg_of_neg hn5 hn4
  exact mul_pos (mul_pos (mul_pos hp54 hp2) hp1) hp0

theorem sixNodeNodalWeight_four_neg
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    sixNodeNodalWeight lam 4 < 0 := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have hs : (Finset.univ.erase (4 : Fin 6)) = {0, 1, 2, 3, 5} := by decide
  simp [sixNodeNodalWeight, Lagrange.nodalWeight, hs]
  have h42 : lam 2 < lam 4 := lt_trans h23 h34
  have h41 : lam 1 < lam 4 := lt_trans h12 h42
  have h40 : lam 0 < lam 4 := lt_trans h01 h41
  have hn5 : (lam 4 - lam 5)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr h45)
  have hp3 : 0 < (lam 4 - lam 3)⁻¹ := inv_pos.mpr (sub_pos.mpr h34)
  have hp2 : 0 < (lam 4 - lam 2)⁻¹ := inv_pos.mpr (sub_pos.mpr h42)
  have hp1 : 0 < (lam 4 - lam 1)⁻¹ := inv_pos.mpr (sub_pos.mpr h41)
  have hp0 : 0 < (lam 4 - lam 0)⁻¹ := inv_pos.mpr (sub_pos.mpr h40)
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn5 hp3) hp2) hp1)
    hp0

theorem sixNodeNodalWeight_five_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    0 < sixNodeNodalWeight lam 5 := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  have hs : (Finset.univ.erase (5 : Fin 6)) = {0, 1, 2, 3, 4} := by decide
  simp [sixNodeNodalWeight, Lagrange.nodalWeight, hs]
  have h53 : lam 3 < lam 5 := lt_trans h34 h45
  have h52 : lam 2 < lam 5 := lt_trans h23 h53
  have h51 : lam 1 < lam 5 := lt_trans h12 h52
  have h50 : lam 0 < lam 5 := lt_trans h01 h51
  have hp4 : 0 < (lam 5 - lam 4)⁻¹ := inv_pos.mpr (sub_pos.mpr h45)
  have hp3 : 0 < (lam 5 - lam 3)⁻¹ := inv_pos.mpr (sub_pos.mpr h53)
  have hp2 : 0 < (lam 5 - lam 2)⁻¹ := inv_pos.mpr (sub_pos.mpr h52)
  have hp1 : 0 < (lam 5 - lam 1)⁻¹ := inv_pos.mpr (sub_pos.mpr h51)
  have hp0 : 0 < (lam 5 - lam 0)⁻¹ := inv_pos.mpr (sub_pos.mpr h50)
  exact mul_pos (mul_pos (mul_pos (mul_pos hp4 hp3) hp2) hp1) hp0

/-- The cubic node signs on the positive six-node fixed sheet in the cubic sign lemma. Equivalently, the cubic has one root in each of the three gaps
`(lam 0,lam 1)`, `(lam 2,lam 3)`, `(lam 4,lam 5)`. -/
def SixNodeFixedSheetCubicSigns
    (lam : Fin 6 → ℝ) (P : ℝ[X]) : Prop :=
  P.eval (lam 0) < 0 ∧ 0 < P.eval (lam 1) ∧
    0 < P.eval (lam 2) ∧ P.eval (lam 3) < 0 ∧
      P.eval (lam 4) < 0 ∧ 0 < P.eval (lam 5)

/-- Positive six-node recovery turns the fixed-sheet cubic signs into the
`(+,+,-,-,+,+)` signs of the recovered monic quadratic. -/
theorem SixNodeFactorPhase.secondKind_nodeSigns
    {lam : Fin 6 → ℝ} {phase : SixNodeFactorPhase lam}
    (hord : SixNodeStrictOrder lam)
    (hw : ∀ i : Fin 6, 0 < phase.weight i)
    (hH : 0 < phase.energy)
    (hP : SixNodeFixedSheetCubicSigns lam phase.cubic) :
    0 < phase.secondKind.eval (lam 0) ∧
      0 < phase.secondKind.eval (lam 1) ∧
      phase.secondKind.eval (lam 2) < 0 ∧
      phase.secondKind.eval (lam 3) < 0 ∧
      0 < phase.secondKind.eval (lam 4) ∧
      0 < phase.secondKind.eval (lam 5) := by
  rcases hP with ⟨hP0, hP1, hP2, hP3, hP4, hP5⟩
  have hc0 := sixNodeNodalWeight_zero_neg hord
  have hc1 := sixNodeNodalWeight_one_pos hord
  have hc2 := sixNodeNodalWeight_two_neg hord
  have hc3 := sixNodeNodalWeight_three_pos hord
  have hc4 := sixNodeNodalWeight_four_neg hord
  have hc5 := sixNodeNodalWeight_five_pos hord
  have h0 : phase.energy * sixNodeNodalWeight lam 0 *
      phase.secondKind.eval (lam 0) < 0 := by
    rw [← phase.recovery 0]
    exact mul_neg_of_pos_of_neg (hw 0) hP0
  have h1 : 0 < phase.energy * sixNodeNodalWeight lam 1 *
      phase.secondKind.eval (lam 1) := by
    rw [← phase.recovery 1]
    exact mul_pos (hw 1) hP1
  have h2 : 0 < phase.energy * sixNodeNodalWeight lam 2 *
      phase.secondKind.eval (lam 2) := by
    rw [← phase.recovery 2]
    exact mul_pos (hw 2) hP2
  have h3 : phase.energy * sixNodeNodalWeight lam 3 *
      phase.secondKind.eval (lam 3) < 0 := by
    rw [← phase.recovery 3]
    exact mul_neg_of_pos_of_neg (hw 3) hP3
  have h4 : phase.energy * sixNodeNodalWeight lam 4 *
      phase.secondKind.eval (lam 4) < 0 := by
    rw [← phase.recovery 4]
    exact mul_neg_of_pos_of_neg (hw 4) hP4
  have h5 : 0 < phase.energy * sixNodeNodalWeight lam 5 *
      phase.secondKind.eval (lam 5) := by
    rw [← phase.recovery 5]
    exact mul_pos (hw 5) hP5
  exact ⟨pos_of_mul_neg_right h0 (mul_neg_of_pos_of_neg hH hc0).le,
    pos_of_mul_pos_right h1 (mul_pos hH hc1).le,
    neg_of_mul_pos_right h2 (mul_neg_of_pos_of_neg hH hc2).le,
    neg_of_mul_neg_right h3 (mul_pos hH hc3).le,
    pos_of_mul_neg_right h4 (mul_neg_of_pos_of_neg hH hc4).le,
    pos_of_mul_pos_right h5 (mul_pos hH hc5).le⟩

/-- Boundary version of `secondKind_nodeSigns`.  Zero weights give weak
quadratic signs and therefore allow roots at the four rectangle endpoints. -/
theorem SixNodeFactorPhase.secondKind_nodeSigns_weak
    {lam : Fin 6 → ℝ} {phase : SixNodeFactorPhase lam}
    (hord : SixNodeStrictOrder lam)
    (hw : ∀ i : Fin 6, 0 ≤ phase.weight i)
    (hH : 0 < phase.energy)
    (hP : SixNodeFixedSheetCubicSigns lam phase.cubic) :
    0 ≤ phase.secondKind.eval (lam 0) ∧
      0 ≤ phase.secondKind.eval (lam 1) ∧
      phase.secondKind.eval (lam 2) ≤ 0 ∧
      phase.secondKind.eval (lam 3) ≤ 0 ∧
      0 ≤ phase.secondKind.eval (lam 4) ∧
      0 ≤ phase.secondKind.eval (lam 5) := by
  rcases hP with ⟨hP0, hP1, hP2, hP3, hP4, hP5⟩
  have hc0 := sixNodeNodalWeight_zero_neg hord
  have hc1 := sixNodeNodalWeight_one_pos hord
  have hc2 := sixNodeNodalWeight_two_neg hord
  have hc3 := sixNodeNodalWeight_three_pos hord
  have hc4 := sixNodeNodalWeight_four_neg hord
  have hc5 := sixNodeNodalWeight_five_pos hord
  have h0 : phase.energy * sixNodeNodalWeight lam 0 *
      phase.secondKind.eval (lam 0) ≤ 0 := by
    rw [← phase.recovery 0]
    exact mul_nonpos_of_nonneg_of_nonpos (hw 0) hP0.le
  have h1 : 0 ≤ phase.energy * sixNodeNodalWeight lam 1 *
      phase.secondKind.eval (lam 1) := by
    rw [← phase.recovery 1]
    exact mul_nonneg (hw 1) hP1.le
  have h2 : 0 ≤ phase.energy * sixNodeNodalWeight lam 2 *
      phase.secondKind.eval (lam 2) := by
    rw [← phase.recovery 2]
    exact mul_nonneg (hw 2) hP2.le
  have h3 : phase.energy * sixNodeNodalWeight lam 3 *
      phase.secondKind.eval (lam 3) ≤ 0 := by
    rw [← phase.recovery 3]
    exact mul_nonpos_of_nonneg_of_nonpos (hw 3) hP3.le
  have h4 : phase.energy * sixNodeNodalWeight lam 4 *
      phase.secondKind.eval (lam 4) ≤ 0 := by
    rw [← phase.recovery 4]
    exact mul_nonpos_of_nonneg_of_nonpos (hw 4) hP4.le
  have h5 : 0 ≤ phase.energy * sixNodeNodalWeight lam 5 *
      phase.secondKind.eval (lam 5) := by
    rw [← phase.recovery 5]
    exact mul_nonneg (hw 5) hP5.le
  exact ⟨nonneg_of_mul_nonpos_right h0 (mul_neg_of_pos_of_neg hH hc0),
    nonneg_of_mul_nonneg_right h1 (mul_pos hH hc1),
    nonpos_of_mul_nonneg_right h2 (mul_neg_of_pos_of_neg hH hc2),
    nonpos_of_mul_nonpos_right h3 (mul_pos hH hc3),
    nonneg_of_mul_nonpos_right h4 (mul_neg_of_pos_of_neg hH hc4),
    nonneg_of_mul_nonneg_right h5 (mul_pos hH hc5)⟩

theorem polynomial_exists_root_Icc_of_eval_nonneg_nonpos
    {P : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ P.eval a) (hb : P.eval b ≤ 0) :
    ∃ x ∈ Icc a b, P.eval x = 0 := by
  have hz : (0 : ℝ) ∈ Icc (P.eval b) (P.eval a) := ⟨hb, ha⟩
  exact intermediate_value_Icc' hab P.continuous.continuousOn hz

theorem polynomial_exists_root_Icc_of_eval_nonpos_nonneg
    {P : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (ha : P.eval a ≤ 0) (hb : 0 ≤ P.eval b) :
    ∃ x ∈ Icc a b, P.eval x = 0 := by
  have hz : (0 : ℝ) ∈ Icc (P.eval a) (P.eval b) := ⟨ha, hb⟩
  exact intermediate_value_Icc hab P.continuous.continuousOn hz

/-- A monic quadratic with signs `(+,+,-,-,+,+)` on six ordered nodes has
exactly the two labelled roots in the fixed-sheet rectangle. -/
theorem monicQuadratic_factor_in_sixNodeRectangle
    {lam : Fin 6 → ℝ} {K : ℝ[X]}
    (hord : SixNodeStrictOrder lam)
    (hK : K.IsMonicOfDegree 2)
    (hsign : 0 < K.eval (lam 0) ∧ 0 < K.eval (lam 1) ∧
      K.eval (lam 2) < 0 ∧ K.eval (lam 3) < 0 ∧
      0 < K.eval (lam 4) ∧ 0 < K.eval (lam 5)) :
    ∃ rho ∈ Ioo (lam 1) (lam 2),
      ∃ sigma ∈ Ioo (lam 3) (lam 4),
        K = (X - C rho) * (X - C sigma) := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  obtain ⟨rho, hrho, hKrho⟩ :=
    polynomial_exists_root_Ioo_of_eval_pos_neg h12 hsign.2.1 hsign.2.2.1
  obtain ⟨sigma, hsigma, hKsigma⟩ :=
    polynomial_exists_root_Ioo_of_eval_neg_pos h34 hsign.2.2.2.1
      hsign.2.2.2.2.1
  have hrs : rho ≠ sigma := by
    exact ne_of_lt (lt_trans hrho.2 (lt_trans h23 hsigma.1))
  have hroots : IsSixNodeReturnedRootPair K rho sigma :=
    ⟨hKrho, hKsigma, hrs⟩
  exact ⟨rho, hrho, sigma, hsigma,
    monicQuadratic_eq_of_returnedRootPair hK hroots⟩

/-- Endpoint-inclusive quadratic rectangle theorem. -/
theorem monicQuadratic_factor_in_sixNodeRectangle_closed
    {lam : Fin 6 → ℝ} {K : ℝ[X]}
    (hord : SixNodeStrictOrder lam)
    (hK : K.IsMonicOfDegree 2)
    (hsign : 0 ≤ K.eval (lam 0) ∧ 0 ≤ K.eval (lam 1) ∧
      K.eval (lam 2) ≤ 0 ∧ K.eval (lam 3) ≤ 0 ∧
      0 ≤ K.eval (lam 4) ∧ 0 ≤ K.eval (lam 5)) :
    ∃ rho ∈ Icc (lam 1) (lam 2),
      ∃ sigma ∈ Icc (lam 3) (lam 4),
        K = (X - C rho) * (X - C sigma) := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  obtain ⟨rho, hrho, hKrho⟩ :=
    polynomial_exists_root_Icc_of_eval_nonneg_nonpos h12.le
      hsign.2.1 hsign.2.2.1
  obtain ⟨sigma, hsigma, hKsigma⟩ :=
    polynomial_exists_root_Icc_of_eval_nonpos_nonneg h34.le
      hsign.2.2.2.1 hsign.2.2.2.2.1
  have hrs : rho ≠ sigma := by
    exact ne_of_lt
      (lt_of_le_of_lt hrho.2 (lt_of_lt_of_le h23 hsigma.1))
  have hroots : IsSixNodeReturnedRootPair K rho sigma :=
    ⟨hKrho, hKsigma, hrs⟩
  exact ⟨rho, hrho, sigma, hsigma,
    monicQuadratic_eq_of_returnedRootPair hK hroots⟩

/-- Orbit root-rectangle bridge for a positive recovered factor
phase. It is strict in the positive six-node interior; the closed rectangle
used follows immediately. -/
theorem SixNodeFactorPhase.exists_secondKind_rootRectangle
    {lam : Fin 6 → ℝ} {phase : SixNodeFactorPhase lam}
    (hord : SixNodeStrictOrder lam)
    (hw : ∀ i : Fin 6, 0 < phase.weight i)
    (hH : 0 < phase.energy)
    (hP : SixNodeFixedSheetCubicSigns lam phase.cubic) :
    ∃ rho ∈ Ioo (lam 1) (lam 2),
      ∃ sigma ∈ Ioo (lam 3) (lam 4),
        phase.secondKind =
          (X - C rho) * (X - C sigma) := by
  exact monicQuadratic_factor_in_sixNodeRectangle hord phase.secondKind_monic
    (phase.secondKind_nodeSigns hord hw hH hP)

/-- Closed-rectangle form matching literally. -/
theorem SixNodeFactorPhase.exists_secondKind_rootRectangle_closed
    {lam : Fin 6 → ℝ} {phase : SixNodeFactorPhase lam}
    (hord : SixNodeStrictOrder lam)
    (hw : ∀ i : Fin 6, 0 < phase.weight i)
    (hH : 0 < phase.energy)
    (hP : SixNodeFixedSheetCubicSigns lam phase.cubic) :
    ∃ rho ∈ Icc (lam 1) (lam 2),
      ∃ sigma ∈ Icc (lam 3) (lam 4),
        phase.secondKind =
          (X - C rho) * (X - C sigma) := by
  obtain ⟨rho, hrho, sigma, hsigma, hfac⟩ :=
    phase.exists_secondKind_rootRectangle hord hw hH hP
  exact ⟨rho, ⟨hrho.1.le, hrho.2.le⟩,
    sigma, ⟨hsigma.1.le, hsigma.2.le⟩, hfac⟩

/-- Edge-and-corner version of the collision identities, allowing zero phase
weights and hence endpoint roots. -/
theorem SixNodeFactorPhase.exists_secondKind_rootRectangle_of_nonnegative
    {lam : Fin 6 → ℝ} {phase : SixNodeFactorPhase lam}
    (hord : SixNodeStrictOrder lam)
    (hw : ∀ i : Fin 6, 0 ≤ phase.weight i)
    (hH : 0 < phase.energy)
    (hP : SixNodeFixedSheetCubicSigns lam phase.cubic) :
    ∃ rho ∈ Icc (lam 1) (lam 2),
      ∃ sigma ∈ Icc (lam 3) (lam 4),
        phase.secondKind =
          (X - C rho) * (X - C sigma) := by
  exact monicQuadratic_factor_in_sixNodeRectangle_closed hord
    phase.secondKind_monic (phase.secondKind_nodeSigns_weak hord hw hH hP)

/-- Canonical-weight corollary: positivity of the energy and of the phase
weights is discharged from the canonical phase relation. -/
theorem IsSixNodeCanonicalFactorPhase.exists_secondKind_rootRectangle
    {lam w : Fin 6 → ℝ} {phase : SixNodeFactorPhase lam}
    (hord : SixNodeStrictOrder lam)
    (hw : ∀ i : Fin 6, 0 < w i)
    (hphase : IsSixNodeCanonicalFactorPhase lam w phase)
    (hP : SixNodeFixedSheetCubicSigns lam phase.cubic) :
    ∃ rho ∈ Ioo (lam 1) (lam 2),
      ∃ sigma ∈ Ioo (lam 3) (lam 4),
        phase.secondKind =
          (X - C rho) * (X - C sigma) := by
  have hphaseWeight : ∀ i : Fin 6, 0 < phase.weight i := by
    intro i
    rw [hphase.weight_eq]
    exact hw i
  have hphaseEnergy : 0 < phase.energy := by
    rw [hphase.energy_eq]
    exact sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  exact phase.exists_secondKind_rootRectangle hord hphaseWeight hphaseEnergy hP

end

end ProofProject
