module

public import RestartedCG.AffineReflectionPolynomialsStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

theorem reflectedNode_involutive (c : ℝ) : Function.Involutive (reflectedNode c) := by
  intro x
  simp only [reflectedNode]
  ring

theorem reflectedNode_injective (c : ℝ) : Function.Injective (reflectedNode c) :=
  (reflectedNode_involutive c).injective

theorem reflectedNodes_card (c : ℝ) (S : Finset ℝ) : (reflectedNodes c S).card = S.card := by
  classical
  exact Finset.card_image_of_injective _ (reflectedNode_injective c)

theorem reflectedNodes_mem {c x : ℝ} {S : Finset ℝ} :
    reflectedNode c x ∈ reflectedNodes c S ↔ x ∈ S := by
  classical
  change reflectedNode c x ∈ S.image (reflectedNode c) ↔ x ∈ S
  constructor
  · rintro h
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h
    exact (reflectedNode_injective c hxy) ▸ hy
  · exact fun h ↦ Finset.mem_image.mpr ⟨x, h, rfl⟩

theorem reflectedNodes_disjoint (c : ℝ) {J A : Finset ℝ} (h : Disjoint J A) :
    Disjoint (reflectedNodes c J) (reflectedNodes c A) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have he : x = reflectedNode c (reflectedNode c x) := ((reflectedNode_involutive c) x).symm
  rw [he] at hx hy
  exact Finset.disjoint_left.mp h (reflectedNodes_mem.mp hx) (reflectedNodes_mem.mp hy)

theorem reflectedNodes_union (c : ℝ) (J A : Finset ℝ) :
    reflectedNodes c (J ∪ A) = reflectedNodes c J ∪ reflectedNodes c A := by
  classical
  simp only [reflectedNodes, Finset.image_union]

theorem reflectedPolynomial_eval (c x : ℝ) (d : ℕ) (P : ℝ[X]) :
    (reflectedPolynomial c d P).eval x = (-1 : ℝ) ^ d * P.eval (reflectedNode c x) := by
  simp only [reflectedPolynomial, eval_mul, eval_C, eval_comp, eval_sub, eval_X, reflectedNode]

theorem affineReflectionPolynomials : AffineReflectionPolynomials := by
  classical
  have hAffine (c : ℝ) : C c - (X : ℝ[X]) = -(X - C c) := by ring
  have hDegree (c : ℝ) : (C c - (X : ℝ[X])).natDegree = 1 := by
    rw [hAffine, natDegree_neg, natDegree_X_sub_C]
  have hLead (c : ℝ) : (C c - (X : ℝ[X])).leadingCoeff = -1 := by
    rw [hAffine, leadingCoeff_neg, (monic_X_sub_C c).leadingCoeff]
  have hDeg (c : ℝ) (d : ℕ) (P : ℝ[X]) :
      (reflectedPolynomial c d P).natDegree = P.natDegree := by
    rw [reflectedPolynomial, natDegree_C_mul (pow_ne_zero _ (by norm_num)), natDegree_comp,
      hDegree, mul_one]
  have hSquared (d : ℕ) : ((-1 : ℝ) ^ d) * ((-1 : ℝ) ^ d) = 1 := by
    rw [← mul_pow]
    norm_num
  have hNodal (c : ℝ) (S : Finset ℝ) :
      Lagrange.nodal (reflectedNodes c S) id = reflectedPolynomial c S.card (Lagrange.nodal S id) := by
    apply Polynomial.funext
    intro x
    rw [reflectedPolynomial_eval, Lagrange.eval_nodal, Lagrange.eval_nodal]
    simp only [reflectedNodes, Finset.prod_image fun _ _ _ _ h ↦ reflectedNode_injective c h, id_eq]
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun y _ ↦ by simp only [reflectedNode]; ring
  refine ⟨hDeg, ?_, ?_, hNodal, ?_⟩
  · intro c d P hP
    refine ⟨(hDeg c d P).trans hP.natDegree_eq, ?_⟩
    rw [Monic.def, reflectedPolynomial, leadingCoeff_C_mul_of_isUnit
      (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))),
      leadingCoeff_comp (by rw [hDegree]; decide), hLead, hP.natDegree_eq,
      hP.monic.leadingCoeff, one_mul]
    exact hSquared _
  · intro c x d P
    rw [reflectedPolynomial_eval, reflectedNode_involutive c x]
  · intro c x S
    rw [hNodal, reflectedPolynomial, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_comp, derivative_sub, derivative_C, derivative_X]
    simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, reflectedNode, zero_sub, eval_neg, eval_one]
    have hx : c - (c - x) = x := by ring
    rw [hx, pow_succ]
    ring

private theorem reflectionCoeffSum (c : ℝ) (m j : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ m) :
    (P.comp (C c - X)).coeff j =
      ∑ i ∈ Finset.range (m + 1), P.coeff i * ((C c - X) ^ i : ℝ[X]).coeff j := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP)]
  simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul]

theorem affineReflectionCoefficientEstimate : AffineReflectionCoefficientEstimate := by
  intro c m
  let M : ℝ[X] := C c - X
  let B := ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), |(M ^ i).coeff j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hDeg : M.natDegree = 1 := by
    dsimp only [M]
    rw [show C c - (X : ℝ[X]) = -(X - C c) from by ring, natDegree_neg, natDegree_X_sub_C]
  refine ⟨B, hB, fun P E hP hE hCoeff j ↦ ?_⟩
  by_cases hj : j ≤ m
  · have hIn : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    rw [reflectionCoeffSum c m j P hP]
    dsimp only [B]
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i ∈ Finset.range (m + 1), |P.coeff i * (M ^ i).coeff j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (hCoeff i) (abs_nonneg _)).trans (by
          rw [mul_comm E]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun j ↦ |(M ^ i).coeff j|) (fun j _ ↦ abs_nonneg _) hIn) hE)
  · change |(P.comp M).coeff j| ≤ _
    have hd : (P.comp M).natDegree < j := by rw [natDegree_comp, hDeg, mul_one]; omega
    rw [coeff_eq_zero_of_natDegree_lt hd, abs_zero]
    exact mul_nonneg hB hE

theorem affineReflectionCoefficientLimits : AffineReflectionCoefficientLimits := by
  intro c m d P Q hP hQ hCoeff j
  have hE (n : ℕ) := reflectionCoeffSum c m j (P n) (hP n)
  have hL := reflectionCoeffSum c m j Q hQ
  simp only [reflectedPolynomial, coeff_C_mul, hE, hL]
  exact (tendsto_finsetSum _ (fun i _ ↦ (hCoeff i).mul_const _)).const_mul _

end RestartedCG
