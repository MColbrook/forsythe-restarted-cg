module

public import ProofProject.SixNodeMovingRootWeightChord
public import ProofProject.ThreeStepChordSummability

@[expose] public section


/-!
# Comparing signed and squared-weight chords

On the unit sphere, coordinatewise squaring is globally two-Lipschitz from
the default product norm to itself.  The product norm is in turn controlled
by the Euclidean squared chord.  These elementary estimates transport the
six-node local squared-weight coercivity estimate to the signed orbit chord
which occurs in the energy budget.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Set

variable {iota : Type*} [Fintype iota] [Nonempty iota]

/-- The square of the default product norm is bounded by the sum of the
coordinate squares. -/
theorem pi_norm_sq_le_sum_sq (x : iota → ℝ) :
    ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, ‖x i‖ = ‖x‖ :=
    (IsGreatest.pi_norm x).1
  calc
    ‖x‖ ^ 2 = x i ^ 2 := by
      rw [← hi, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j))
        (Finset.mem_univ i)

/-- Every coordinate of a real unit vector has absolute value at most one. -/
theorem abs_apply_le_one_of_sum_sq_eq_one {x : iota → ℝ}
    (hx : ∑ i, x i ^ 2 = 1) (i : iota) :
    |x i| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  calc
    x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j))
        (Finset.mem_univ i)
    _ = 1 := hx

/-- On the unit sphere, coordinatewise squaring is two-Lipschitz for the
default product norm. -/
theorem norm_spectralWeight_sub_le_two_norm_sub
    {y v : iota → ℝ}
    (hy : ∑ i, y i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    ‖spectralWeight y - spectralWeight v‖ ≤ 2 * ‖y - v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))]
  intro i
  have hyi := abs_apply_le_one_of_sum_sq_eq_one hy i
  have hvi := abs_apply_le_one_of_sum_sq_eq_one hv i
  have hdiff : |y i - v i| ≤ ‖y - v‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - v) i
  have hsum : |y i + v i| ≤ 2 := by
    calc
      |y i + v i| ≤ |y i| + |v i| := abs_add_le _ _
      _ ≤ 2 := by linarith
  simp only [Pi.sub_apply, spectralWeight, Real.norm_eq_abs]
  rw [sq_sub_sq]
  calc
    |(y i + v i) * (y i - v i)| =
        |y i + v i| * |y i - v i| := abs_mul _ _
    _ ≤ 2 * ‖y - v‖ :=
      mul_le_mul hsum hdiff (abs_nonneg _) (by norm_num)
    _ = 2 * ‖y - v‖ := by ring

/-- Squared-weight displacement is bounded by four times the signed
Euclidean squared chord. -/
theorem norm_spectralWeight_sub_sq_le_four_sum_sq
    {y v : iota → ℝ}
    (hy : ∑ i, y i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    ‖spectralWeight y - spectralWeight v‖ ^ 2 ≤
      4 * ∑ i, (y i - v i) ^ 2 := by
  have hnorm := norm_spectralWeight_sub_le_two_norm_sub hy hv
  have hsq : ‖spectralWeight y - spectralWeight v‖ ^ 2 ≤
      (2 * ‖y - v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hpi := pi_norm_sq_le_sum_sq (y - v)
  calc
    ‖spectralWeight y - spectralWeight v‖ ^ 2 ≤
        (2 * ‖y - v‖) ^ 2 := hsq
    _ = 4 * ‖y - v‖ ^ 2 := by ring
    _ ≤ 4 * ∑ i, (y i - v i) ^ 2 := by
      simpa only [Pi.sub_apply] using
        (mul_le_mul_of_nonneg_left hpi (by norm_num : (0 : ℝ) ≤ 4))

end

end ProofProject
