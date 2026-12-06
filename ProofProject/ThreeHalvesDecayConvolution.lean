module

public import ProofProject.WeightedDichotomyGreenKernel
public import Mathlib.Analysis.PSeries

@[expose] public section


/-!
# Scalar convolution bounds for three-halves decay

Treating the variation of the true Jacobian from the critical Jacobian as a
small linear forcing naturally produces the scale `(N+n)⁻³ᐟ²`.  With the
square-root error weight, both the stable history and the terminal tail are
uniformly bounded.  We prove this by elementary telescoping inequalities for
square roots, avoiding broad numerical or interval computation.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- One reciprocal square root is controlled by a forward square-root
difference.  The constant `3` is loose. -/
theorem inv_sqrt_le_three_mul_sqrt_succ_sub
    (m : ℕ) (hm : 1 ≤ m) :
    (Real.sqrt (m : ℝ))⁻¹ ≤
      3 * (Real.sqrt (((m + 1 : ℕ) : ℝ)) - Real.sqrt (m : ℝ)) := by
  let a := Real.sqrt (m : ℝ)
  let b := Real.sqrt (((m + 1 : ℕ) : ℝ))
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have ha_sq : a ^ 2 = (m : ℝ) := by
    simpa only [a] using Real.sq_sqrt (show (0 : ℝ) ≤ m by positivity)
  have hb_sq : b ^ 2 = (m : ℝ) + 1 := by
    simpa only [b, Nat.cast_add, Nat.cast_one] using
      Real.sq_sqrt (show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity)
  have hb_le : b ≤ 2 * a := by
    apply le_of_sq_le_sq
    · nlinarith
    · positivity
  have hsum : 0 < b + a := by positivity
  have hdiff : b - a = 1 / (b + a) := by
    apply (eq_div_iff hsum.ne').2
    nlinarith
  change a⁻¹ ≤ 3 * (b - a)
  rw [hdiff]
  have hfrac : 1 / a ≤ 3 / (b + a) := by
    rw [div_le_div_iff₀ ha hsum]
    nlinarith
  simpa [div_eq_mul_inv] using hfrac

/-- A three-halves term is controlled by a backward reciprocal-square-root
difference. -/
theorem inv_mul_sqrt_le_four_mul_inv_sqrt_sub_inv_sqrt_succ
    (m : ℕ) (hm : 1 ≤ m) :
    (((m : ℝ) * Real.sqrt (m : ℝ)))⁻¹ ≤
      4 * ((Real.sqrt (m : ℝ))⁻¹ -
        (Real.sqrt (((m + 1 : ℕ) : ℝ)))⁻¹) := by
  let a := Real.sqrt (m : ℝ)
  let b := Real.sqrt (((m + 1 : ℕ) : ℝ))
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have ha_sq : a ^ 2 = (m : ℝ) := by
    simpa only [a] using Real.sq_sqrt (show (0 : ℝ) ≤ m by positivity)
  have hb_sq : b ^ 2 = (m : ℝ) + 1 := by
    simpa only [b, Nat.cast_add, Nat.cast_one] using
      Real.sq_sqrt (show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity)
  have hab_le : a * b ≤ (m : ℝ) + 1 := by
    apply le_of_sq_le_sq
    · rw [mul_pow, ha_sq, hb_sq]
      nlinarith
    · positivity
  have hblock : b * (a + b) ≤ 4 * (m : ℝ) := by
    calc
      b * (a + b) = a * b + b ^ 2 := by ring
      _ ≤ ((m : ℝ) + 1) + ((m : ℝ) + 1) := by
        exact add_le_add hab_le hb_sq.le
      _ ≤ 4 * (m : ℝ) := by linarith
  have hden_left : 0 < (m : ℝ) * a := by positivity
  have hden_right : 0 < a * b * (a + b) := by positivity
  have hdiff : a⁻¹ - b⁻¹ = 1 / (a * b * (a + b)) := by
    field_simp [ha.ne', hb.ne']
    nlinarith
  change (((m : ℝ) * a))⁻¹ ≤ 4 * (a⁻¹ - b⁻¹)
  rw [hdiff]
  have hfrac : 1 / ((m : ℝ) * a) ≤ 4 / (a * b * (a + b)) := by
    rw [div_le_div_iff₀ hden_left hden_right]
    nlinarith [mul_le_mul_of_nonneg_left hblock ha.le]
  simpa [div_eq_mul_inv] using hfrac

/-- A shifted block of reciprocal square roots grows at most like the square
root of its upper endpoint. -/
theorem sum_range_inv_sqrt_nat_add_le_three_sqrt
    (N n : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range n,
      (Real.sqrt ((N + k : ℕ) : ℝ))⁻¹) ≤
        3 * Real.sqrt ((N + n : ℕ) : ℝ) := by
  calc
    (∑ k ∈ Finset.range n,
      (Real.sqrt ((N + k : ℕ) : ℝ))⁻¹)
        ≤ ∑ k ∈ Finset.range n,
            3 * (Real.sqrt ((N + k + 1 : ℕ) : ℝ) -
              Real.sqrt ((N + k : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro k hk
          simpa only [Nat.add_assoc, Nat.cast_add, Nat.cast_one] using
            inv_sqrt_le_three_mul_sqrt_succ_sub (N + k)
              (hN.trans (Nat.le_add_right N k))
    _ = 3 * (Real.sqrt ((N + n : ℕ) : ℝ) - Real.sqrt (N : ℝ)) := by
          rw [← Finset.mul_sum]
          simpa only [Nat.add_assoc, Nat.cast_add, Nat.cast_one,
            Nat.cast_zero, add_zero] using
            congrArg (fun x : ℝ ↦ 3 * x)
              (Finset.sum_range_sub
                (fun k ↦ Real.sqrt (((N + k : ℕ) : ℝ))) n)
    _ ≤ 3 * Real.sqrt ((N + n : ℕ) : ℝ) := by
          nlinarith [Real.sqrt_nonneg (N : ℝ)]

/-- The shifted three-halves tail is summable. -/
theorem summable_nat_add_inv_mul_sqrt (M : ℕ) (hM : 1 ≤ M) :
    Summable (fun j : ℕ ↦
      (((M + j : ℕ) : ℝ) * Real.sqrt ((M + j : ℕ) : ℝ))⁻¹) := by
  apply summable_of_sum_range_le
  · intro j
    positivity
  · intro K
    calc
      (∑ j ∈ Finset.range K,
        ((((M + j : ℕ) : ℝ) * Real.sqrt ((M + j : ℕ) : ℝ)))⁻¹)
          ≤ ∑ j ∈ Finset.range K,
              4 * ((Real.sqrt ((M + j : ℕ) : ℝ))⁻¹ -
                (Real.sqrt ((M + j + 1 : ℕ) : ℝ))⁻¹) := by
            apply Finset.sum_le_sum
            intro j hj
            simpa only [Nat.add_assoc, Nat.cast_add, Nat.cast_one] using
              inv_mul_sqrt_le_four_mul_inv_sqrt_sub_inv_sqrt_succ
                (M + j) (hM.trans (Nat.le_add_right M j))
      _ = 4 * ((Real.sqrt (M : ℝ))⁻¹ -
            (Real.sqrt ((M + K : ℕ) : ℝ))⁻¹) := by
            rw [← Finset.mul_sum]
            simpa [Nat.add_assoc, sub_eq_add_neg, add_comm] using
              congrArg (fun x : ℝ ↦ 4 * x)
                (Finset.sum_range_sub
                  (fun k ↦ -(Real.sqrt (((M + k : ℕ) : ℝ)))⁻¹) K)
      _ ≤ 4 * (Real.sqrt (M : ℝ))⁻¹ := by
            have : 0 ≤ (Real.sqrt ((M + K : ℕ) : ℝ))⁻¹ := by positivity
            nlinarith

/-- The three-halves tail has the explicit telescoping bound `4 / √M`. -/
theorem tsum_nat_add_inv_mul_sqrt_le_four_inv_sqrt
    (M : ℕ) (hM : 1 ≤ M) :
    (∑' j : ℕ,
      (((M + j : ℕ) : ℝ) * Real.sqrt ((M + j : ℕ) : ℝ))⁻¹) ≤
        4 * (Real.sqrt (M : ℝ))⁻¹ := by
  apply Real.tsum_le_of_sum_range_le
  · intro j
    positivity
  · intro K
    calc
      (∑ j ∈ Finset.range K,
        ((((M + j : ℕ) : ℝ) * Real.sqrt ((M + j : ℕ) : ℝ)))⁻¹)
          ≤ ∑ j ∈ Finset.range K,
              4 * ((Real.sqrt ((M + j : ℕ) : ℝ))⁻¹ -
                (Real.sqrt ((M + j + 1 : ℕ) : ℝ))⁻¹) := by
            apply Finset.sum_le_sum
            intro j hj
            simpa only [Nat.add_assoc, Nat.cast_add, Nat.cast_one] using
              inv_mul_sqrt_le_four_mul_inv_sqrt_sub_inv_sqrt_succ
                (M + j) (hM.trans (Nat.le_add_right M j))
      _ = 4 * ((Real.sqrt (M : ℝ))⁻¹ -
            (Real.sqrt ((M + K : ℕ) : ℝ))⁻¹) := by
            rw [← Finset.mul_sum]
            simpa [Nat.add_assoc, sub_eq_add_neg, add_comm] using
              congrArg (fun x : ℝ ↦ 4 * x)
                (Finset.sum_range_sub
                  (fun k ↦ -(Real.sqrt (((M + k : ℕ) : ℝ)))⁻¹) K)
      _ ≤ 4 * (Real.sqrt (M : ℝ))⁻¹ := by
            have : 0 ≤ (Real.sqrt ((M + K : ℕ) : ℝ))⁻¹ := by positivity
            nlinarith

/-- Stable history with the Euler stable factor `(N+k)/(N+n)` is uniformly
bounded at the three-halves forcing scale. -/
theorem inv_sqrt_mul_stable_threeHalves_sum_le_three
    (N n : ℕ) (hN : 1 ≤ N) :
    (Real.sqrt ((N + n : ℕ) : ℝ))⁻¹ *
      (∑ k ∈ Finset.range n,
        (Real.sqrt ((N + k : ℕ) : ℝ))⁻¹) ≤ 3 := by
  have hM : 1 ≤ N + n := hN.trans (Nat.le_add_right N n)
  have hsqrt : 0 < Real.sqrt ((N + n : ℕ) : ℝ) :=
    Real.sqrt_pos.2 (by positivity)
  calc
    (Real.sqrt ((N + n : ℕ) : ℝ))⁻¹ *
      (∑ k ∈ Finset.range n,
        (Real.sqrt ((N + k : ℕ) : ℝ))⁻¹)
      ≤ (Real.sqrt ((N + n : ℕ) : ℝ))⁻¹ *
          (3 * Real.sqrt ((N + n : ℕ) : ℝ)) := by
        gcongr
        exact sum_range_inv_sqrt_nat_add_le_three_sqrt N n hN
    _ = 3 := by field_simp

/-- Terminal history at the three-halves forcing scale is uniformly bounded
after multiplication by the square-root output weight. -/
theorem sqrt_mul_terminal_threeHalves_tsum_le_four
    (N n : ℕ) (hN : 1 ≤ N) :
    Real.sqrt ((N + n : ℕ) : ℝ) *
      (∑' j : ℕ,
        (((N + n + j : ℕ) : ℝ) *
          Real.sqrt ((N + n + j : ℕ) : ℝ))⁻¹) ≤ 4 := by
  have hM : 1 ≤ N + n := hN.trans (Nat.le_add_right N n)
  have hsqrt : 0 < Real.sqrt ((N + n : ℕ) : ℝ) :=
    Real.sqrt_pos.2 (by positivity)
  calc
    Real.sqrt ((N + n : ℕ) : ℝ) *
      (∑' j : ℕ,
        (((N + n + j : ℕ) : ℝ) *
          Real.sqrt ((N + n + j : ℕ) : ℝ))⁻¹)
      ≤ Real.sqrt ((N + n : ℕ) : ℝ) *
          (4 * (Real.sqrt ((N + n : ℕ) : ℝ))⁻¹) := by
        gcongr
        simpa only [Nat.add_assoc] using
          tsum_nat_add_inv_mul_sqrt_le_four_inv_sqrt (N + n) hM
    _ = 4 := by field_simp

end

end ProofProject
