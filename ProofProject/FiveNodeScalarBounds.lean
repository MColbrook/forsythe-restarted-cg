module

public import Mathlib

@[expose] public section


/-!
# Elementary scalar bounds for the five-node return

These estimates control the rational factors which occur after writing a
five-node return in terms of `r = δ / x`.  They are independent
of the spectral dynamics.
-/

namespace ProofProject

theorem fiveNode_one_sub_bounds {r : ℝ} (hr : |r| ≤ 1 / 2) :
    1 / 2 ≤ 1 - r ∧ 1 - r ≤ 3 / 2 := by
  rw [abs_le] at hr
  constructor <;> linarith

theorem fiveNode_one_sub_ne_zero {r : ℝ} (hr : |r| ≤ 1 / 2) :
    1 - r ≠ 0 := by
  have h := (fiveNode_one_sub_bounds hr).1
  positivity

theorem fiveNode_abs_one_sub_ge_half {r : ℝ} (hr : |r| ≤ 1 / 2) :
    1 / 2 ≤ |1 - r| := by
  have hpos : 0 < 1 - r := by
    linarith [(fiveNode_one_sub_bounds hr).1]
  rw [abs_of_pos hpos]
  exact (fiveNode_one_sub_bounds hr).1

theorem fiveNode_one_sub_sq_ge_quarter {r : ℝ} (hr : |r| ≤ 1 / 2) :
    1 / 4 ≤ (1 - r) ^ 2 := by
  have h := (fiveNode_one_sub_bounds hr).1
  nlinarith [sq_nonneg (1 - r - 1 / 2)]

theorem fiveNode_inv_one_sub_sq_le_four {r : ℝ} (hr : |r| ≤ 1 / 2) :
    ((1 - r) ^ 2)⁻¹ ≤ 4 := by
  have hsq := fiveNode_one_sub_sq_ge_quarter hr
  have hpos : 0 < (1 - r) ^ 2 := by
    nlinarith
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith

theorem fiveNode_abs_inv_one_sub_sq_sub_one_le {r : ℝ}
    (hr : |r| ≤ 1 / 2) :
    |((1 - r) ^ 2)⁻¹ - 1| ≤ 10 * |r| := by
  have hrange := fiveNode_one_sub_bounds hr
  have hne := fiveNode_one_sub_ne_zero hr
  have hden : 0 < (1 - r) ^ 2 := sq_pos_of_ne_zero hne
  have hdenLower := fiveNode_one_sub_sq_ge_quarter hr
  have htwo : |2 - r| ≤ 5 / 2 := by
    rw [abs_of_pos]
    · rw [abs_le] at hr
      linarith
    · linarith
  have hid : ((1 - r) ^ 2)⁻¹ - 1 = r * (2 - r) / (1 - r) ^ 2 := by
    field_simp [hne]
    ring
  rw [hid, abs_div, abs_mul, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  nlinarith [abs_nonneg r]

theorem fiveNode_one_sub_two_mul_div_sq_identity {r : ℝ}
    (hne : 1 - r ≠ 0) :
    (1 - 2 * r) / (1 - r) ^ 2 - 1 = -(r ^ 2) / (1 - r) ^ 2 := by
  field_simp [hne]
  ring

theorem fiveNode_abs_one_sub_two_mul_div_sq_sub_one_le {r : ℝ}
    (hr : |r| ≤ 1 / 2) :
    |(1 - 2 * r) / (1 - r) ^ 2 - 1| ≤ 4 * r ^ 2 := by
  have hne := fiveNode_one_sub_ne_zero hr
  have hden : 0 < (1 - r) ^ 2 := sq_pos_of_ne_zero hne
  have hdenLower := fiveNode_one_sub_sq_ge_quarter hr
  rw [fiveNode_one_sub_two_mul_div_sq_identity hne, abs_div, abs_neg,
    abs_of_nonneg (sq_nonneg r), abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  nlinarith [sq_nonneg r]

theorem fiveNode_abs_div_one_sub_le_two_abs {x r : ℝ}
    (hr : |r| ≤ 1 / 2) :
    |x / (1 - r)| ≤ 2 * |x| := by
  have hden : 0 < 1 - r := by
    linarith [(fiveNode_one_sub_bounds hr).1]
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  nlinarith [abs_nonneg x, (fiveNode_one_sub_bounds hr).1]

theorem fiveNode_abs_div_one_sub_sq_le_four_abs {x r : ℝ}
    (hr : |r| ≤ 1 / 2) :
    |x / (1 - r) ^ 2| ≤ 4 * |x| := by
  have hne := fiveNode_one_sub_ne_zero hr
  have hden : 0 < (1 - r) ^ 2 := sq_pos_of_ne_zero hne
  rw [abs_div, abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  nlinarith [abs_nonneg x, fiveNode_one_sub_sq_ge_quarter hr]

end ProofProject
