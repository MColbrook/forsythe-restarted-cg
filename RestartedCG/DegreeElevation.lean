module

public import RestartedCG.DegreeElevationStatement

@[expose] public section


open Polynomial
open scoped BigOperators Topology

namespace ForsytheCG

private theorem elevationSingleNormalize (P : ℝ[X]) (m : ℕ) (a : ℕ → ℝ) (R t : ℝ)
    (hR : R ≠ 0) (ha : ∀ j < m, a j ≠ 0) :
    (elevatePolynomial P m a R).eval t / elevateDenominator m a R =
      P.eval t * ∏ j ∈ Finset.range m, (1 - R⁻¹ * t / a j) := by
  rw [elevatePolynomial, eval_mul, eval_prod, mul_div_assoc, elevateDenominator,
    ← Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := ha j (Finset.mem_range.mp hj)
  simp only [eval_sub, eval_X, eval_C]
  field_simp [hR, hj']
  ring

theorem elevationBoundedProduct : ElevationBoundedProduct := by
  intro P Q m p q R t hR hnodes
  rw [elevateNormalized, ← div_mul_div_comm,
    elevationSingleNormalize P m p R t hR (fun j hj ↦ (hnodes j hj).1),
    elevationSingleNormalize Q m q R t hR (fun j hj ↦ (hnodes j hj).2),
    Finset.prod_mul_distrib]
  ring

private theorem distantLinearEval (a z : ℝ) : (distantLinearFactor a).eval z = 1 - z / a := by
  simp only [distantLinearFactor, eval_sub, eval_one, eval_mul, eval_X, eval_C, div_eq_mul_inv]

private theorem distantLinearDerivative (a z : ℝ) :
    (distantLinearFactor a).derivative.eval z = -a⁻¹ := by
  simp [distantLinearFactor, derivative_mul]

theorem elevationScaledProduct : ElevationScaledProduct := by
  intro P Q m r p q ε z hε hnodes hbase
  have hcore : ε ^ 8 * (P.eval (z / ε) * Q.eval (z / ε)) =
      ∏ i ∈ Finset.range 8, (z - ε * r i) := by
    rw [← eval_mul, hbase, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [show ε ^ 8 = ∏ _i ∈ Finset.range 8, ε by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    field_simp [hε]
  have hz : ε * (z / ε) = z := by field_simp
  calc
    _ = (ε ^ 8 * (P.eval (z / ε) * Q.eval (z / ε))) *
        ∏ j ∈ Finset.range m, (1 - z / p j) * (1 - z / q j) := by
      rw [elevationBoundedProduct P Q m p q ε⁻¹ (z / ε) (inv_ne_zero hε) hnodes]
      simp only [inv_inv, hz, mul_assoc]
    _ = _ := by
      rw [hcore]
      simp only [distantScaledProduct, distantPair, eval_mul, eval_prod, eval_sub, eval_X, eval_C,
        distantLinearEval]

theorem elevationBoundedLimit : ElevationBoundedLimit := by
  intro P Q m p q t
  have hcont : Continuous
      (fun ε : ℝ ↦ P.eval t * Q.eval t *
        ∏ j ∈ Finset.range m, (1 - ε * t / p j) * (1 - ε * t / q j)) := by
    fun_prop
  simpa [ContinuousAt] using hcont.continuousAt (x := (0 : ℝ))

private theorem distantSplit (m : ℕ) (r p q : ℕ → ℝ) (ε : ℝ) (j : ℕ) (hj : j < m) :
    distantScaledProduct m r p q ε =
      ((∏ i ∈ Finset.range 8, (X - C (ε * r i))) *
        ∏ k ∈ (Finset.range m).erase j, distantPair p q k) * distantPair p q j := by
  rw [distantScaledProduct, ← Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hj), mul_assoc]

private theorem distantRemainingPositive (m : ℕ) (r p q : ℕ → ℝ) (ε z : ℝ) (j : ℕ)
    (hj : j < m) (hpos : ∀ k < m, 0 < p k ∧ p k < q k)
    (horder : ∀ i k, i < k → k < m → q i < p k)
    (hcore : ∀ i < 8, ε * r i < p j) (hp : p j ≤ z) (hq : z ≤ q j) :
    0 < (((∏ i ∈ Finset.range 8, (X - C (ε * r i))) *
        ∏ k ∈ (Finset.range m).erase j, distantPair p q k) : ℝ[X]).eval z := by
  simp only [eval_mul, eval_prod, eval_sub, eval_X, eval_C, distantPair, distantLinearEval]
  refine mul_pos (Finset.prod_pos fun i hi ↦ sub_pos.mpr ((hcore i (Finset.mem_range.mp hi)).trans_le hp))
    (Finset.prod_pos ?_)
  intro k hk
  obtain ⟨hkj, hk⟩ := Finset.mem_erase.mp hk
  have hk' := Finset.mem_range.mp hk
  obtain ⟨hpk, hpq⟩ := hpos k hk'
  have hqk := hpk.trans hpq
  rcases lt_or_gt_of_ne hkj with hkj | hjk
  · have hqz := (horder k j hkj hj).trans_le hp
    have hpz := hpq.trans hqz
    exact mul_pos_of_neg_of_neg
      (sub_neg.mpr ((lt_div_iff₀ hpk).mpr (by simpa using hpz)))
      (sub_neg.mpr ((lt_div_iff₀ hqk).mpr (by simpa using hqz)))
  · have hzp := hq.trans_lt (horder j k hjk hk')
    have hzq := hzp.trans hpq
    exact mul_pos (sub_pos.mpr ((div_lt_iff₀ hpk).mpr (by simpa using hzp)))
      (sub_pos.mpr ((div_lt_iff₀ hqk).mpr (by simpa using hzq)))

theorem elevationDistantRootSigns : ElevationDistantRootSigns := by
  intro m r p q ε j hj hpos horder
  let B : ℝ[X] := (∏ i ∈ Finset.range 8, (X - C (ε * r i))) *
    ∏ k ∈ (Finset.range m).erase j, distantPair p q k
  dsimp only
  have hsplit : distantScaledProduct m r p q ε = B * distantPair p q j :=
    distantSplit m r p q ε j hj
  rw [hsplit]
  obtain ⟨hp, hpq⟩ := hpos j hj
  have hq := hp.trans hpq
  have hpv : (distantPair p q j).eval (p j) = 0 := by
    simp [distantPair, distantLinearEval, div_self hp.ne']
  have hqv : (distantPair p q j).eval (q j) = 0 := by
    simp [distantPair, distantLinearEval, div_self hq.ne']
  refine ⟨by rw [eval_mul, hpv, mul_zero], by rw [eval_mul, hqv, mul_zero], ?_⟩
  intro hcore
  have hBp : 0 < B.eval (p j) :=
    distantRemainingPositive m r p q ε (p j) j hj hpos horder hcore le_rfl hpq.le
  have hBq : 0 < B.eval (q j) :=
    distantRemainingPositive m r p q ε (q j) j hj hpos horder hcore hpq.le le_rfl
  have hdp : (distantPair p q j).derivative.eval (p j) < 0 := by
    simp only [distantPair, derivative_mul, eval_add, eval_mul, distantLinearEval,
      distantLinearDerivative, div_self hp.ne', sub_self, zero_mul, add_zero]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hp))
      (sub_pos.mpr ((div_lt_iff₀ hq).mpr (by simpa using hpq)))
  have hdq : 0 < (distantPair p q j).derivative.eval (q j) := by
    simp only [distantPair, derivative_mul, eval_add, eval_mul, distantLinearEval,
      distantLinearDerivative, div_self hq.ne', sub_self, mul_zero, zero_add]
    exact mul_pos_of_neg_of_neg
      (sub_neg.mpr ((lt_div_iff₀ hp).mpr (by simpa using hpq)))
      (neg_neg_of_pos (inv_pos.mpr hq))
  constructor
  · simpa only [derivative_mul, eval_add, eval_mul, hpv, mul_zero, zero_add]
      using mul_neg_of_pos_of_neg hBp hdp
  · simpa only [derivative_mul, eval_add, eval_mul, hqv, mul_zero, zero_add]
      using mul_pos hBq hdq

theorem elevationDistantRightSide : ElevationDistantRightSide := by
  intro m r p q ε c z j hε hc hj hpos horder hcore hp hlevel
  by_contra! hq
  have hB := distantRemainingPositive m r p q ε z j hj hpos horder hcore hp hq
  have hpair : (distantPair p q j).eval z ≤ 0 := by
    obtain ⟨hP, hPQ⟩ := hpos j hj
    have hQ := hP.trans hPQ
    rw [distantPair, eval_mul, distantLinearEval, distantLinearEval]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((le_div_iff₀ hP).mpr (by simpa using hp)))
      (sub_nonneg.mpr ((div_le_iff₀ hQ).mpr (by simpa using hq)))
  rw [distantSplit m r p q ε j hj, eval_mul] at hlevel
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos hB.le hpair
  rw [hlevel] at hnonpos
  have heven : 0 < ε ^ 8 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
    exact sq_pos_of_ne_zero (pow_ne_zero _ hε)
  exact (not_le_of_gt (mul_pos heven hc)) hnonpos

end ForsytheCG