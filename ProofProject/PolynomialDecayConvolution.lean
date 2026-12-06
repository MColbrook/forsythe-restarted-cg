module

public import ProofProject.WeightedDichotomyGreenKernel
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section


/-!
# Scalar convolution bounds for quadratic forcing

The restart-four shadow problem uses a forcing of size `(N+n)⁻²` and
measures errors with the growing weight `√(N+n)`. The stable part of the
critical evolution contributes one harmonic sum; the terminal part
contributes a quadratic tail. This module treats those two scalar facts.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- Every positive shift of the inverse-square series is summable. -/
theorem summable_nat_add_inv_sq (M : ℕ) :
    Summable (fun j : ℕ ↦ (((M + j : ℕ) : ℝ) ^ 2)⁻¹) := by
  have h := summable_pow_div_add (1 : ℝ) 2 M (by omega)
  simpa [one_div, Nat.cast_add, add_comm, abs_of_nonneg] using h

/-- The quadratic tail starting at a positive natural number is at most
twice its first reciprocal scale. -/
theorem tsum_nat_add_inv_sq_le_two_div (M : ℕ) (hM : 1 ≤ M) :
    (∑' j : ℕ, (((M + j : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 / (M : ℝ) := by
  apply Real.tsum_le_of_sum_range_le
  · intro j
    positivity
  · intro K
    have hshift :
        (∑ i ∈ Finset.range K, (((M + i : ℕ) : ℝ) ^ 2)⁻¹) =
          ∑ i ∈ Finset.Ico M (M + K), ((i : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [hshift]
    calc
      (∑ i ∈ Finset.Ico M (M + K), ((i : ℝ) ^ 2)⁻¹)
          ≤ ∑ i ∈ Finset.Icc M (M + K), ((i : ℝ) ^ 2)⁻¹ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.Ico_subset_Icc_self
            · intro i _ _
              positivity
      _ = ((M : ℝ) ^ 2)⁻¹ +
            ∑ i ∈ Finset.Ioc M (M + K), ((i : ℝ) ^ 2)⁻¹ := by
              rw [Finset.Icc_eq_cons_Ioc (Nat.le_add_right M K), Finset.sum_cons]
      _ ≤ ((M : ℝ) ^ 2)⁻¹ + ((M : ℝ)⁻¹ - ((M + K : ℕ) : ℝ)⁻¹) := by
            gcongr
            exact sum_Ioc_inv_sq_le_sub (Nat.ne_of_gt hM) (Nat.le_add_right M K)
      _ ≤ (M : ℝ)⁻¹ + (M : ℝ)⁻¹ := by
            have hMreal : (1 : ℝ) ≤ M := by exact_mod_cast hM
            apply add_le_add
            · calc
                ((M : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ := by
                  rw [inv_le_inv₀ (by positivity) (by positivity)]
                  nlinarith
                _ ≤ (M : ℝ)⁻¹ := le_rfl
            · exact sub_le_self _ (by positivity)
      _ = 2 / (M : ℝ) := by ring

/-- A harmonic block starting at `N ≥ 1` is controlled by the harmonic
number at its upper endpoint. -/
theorem sum_range_nat_add_inv_le_harmonic (N n : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range n, ((N + k : ℕ) : ℝ)⁻¹) ≤
      (harmonic (N + n) : ℝ) := by
  have hshift :
      (∑ k ∈ Finset.range n, ((N + k : ℕ) : ℝ)⁻¹) =
        ∑ k ∈ Finset.Ico N (N + n), ((k : ℝ))⁻¹ := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [hshift]
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    simp only [Finset.mem_Icc]
    exact ⟨hN.trans hk.1, hk.2.le⟩
  · intro k _ _
    positivity

/-- Harmonic growth is absorbed by a square-root weight.  The
loose constant `3` keeps all later shadow estimates elementary. -/
theorem harmonic_div_sqrt_le_three (M : ℕ) (hM : 1 ≤ M) :
    (harmonic M : ℝ) / Real.sqrt M ≤ 3 := by
  have hMreal : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hsqrt_one : (1 : ℝ) ≤ Real.sqrt M := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ M by positivity)]
  have hlog : Real.log (M : ℝ) ≤ 2 * Real.sqrt M := by
    have h := Real.log_natCast_le_rpow_div M (ε := (1 / 2 : ℝ)) (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    simpa [div_eq_mul_inv, mul_comm] using h
  apply (div_le_iff₀ hsqrt_pos).2
  calc
    (harmonic M : ℝ) ≤ 1 + Real.log M := harmonic_le_one_add_log M
    _ ≤ 3 * Real.sqrt M := by linarith

/-- The stable scalar convolution for quadratic forcing is uniformly
bounded after multiplication by the square-root error weight. -/
theorem sqrt_mul_stable_quadratic_sum_le_three
    (N n : ℕ) (hN : 1 ≤ N) :
    Real.sqrt (N + n : ℝ) *
        (∑ k ∈ Finset.range n,
          (((N + n : ℕ) : ℝ)⁻¹ * ((N + k : ℕ) : ℝ)⁻¹)) ≤ 3 := by
  have hM : 1 ≤ N + n := hN.trans (Nat.le_add_right N n)
  have hsqrt_pos : 0 < Real.sqrt (N + n : ℝ) := Real.sqrt_pos.2 (by positivity)
  calc
    Real.sqrt (N + n : ℝ) *
        (∑ k ∈ Finset.range n,
          (((N + n : ℕ) : ℝ)⁻¹ * ((N + k : ℕ) : ℝ)⁻¹)) =
        (∑ k ∈ Finset.range n, ((N + k : ℕ) : ℝ)⁻¹) /
          Real.sqrt (N + n : ℝ) := by
            rw [Finset.mul_sum]
            rw [div_eq_mul_inv, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            simp only [Nat.cast_add]
            have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (N : ℝ) + n by positivity)
            field_simp
            nlinarith
    _ ≤ (harmonic (N + n) : ℝ) / Real.sqrt (N + n : ℝ) := by
          gcongr
          exact sum_range_nat_add_inv_le_harmonic N n hN
    _ ≤ 3 := by
      simpa only [Nat.cast_add] using harmonic_div_sqrt_le_three (N + n) hM

/-- The terminal quadratic tail is uniformly bounded after multiplication
by the square-root error weight. -/
theorem sqrt_mul_terminal_quadratic_tsum_le_two
    (N n : ℕ) (hN : 1 ≤ N) :
    Real.sqrt (N + n : ℝ) *
        (∑' j : ℕ, (((N + n + j : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 := by
  have hM : 1 ≤ N + n := hN.trans (Nat.le_add_right N n)
  have hMreal : (1 : ℝ) ≤ N + n := by exact_mod_cast hM
  have hsqrt_pos : 0 < Real.sqrt (N + n : ℝ) := Real.sqrt_pos.2 (by positivity)
  calc
    Real.sqrt (N + n : ℝ) *
        (∑' j : ℕ, (((N + n + j : ℕ) : ℝ) ^ 2)⁻¹)
        ≤ Real.sqrt (N + n : ℝ) * (2 / (N + n : ℝ)) := by
          gcongr
          simpa [Nat.add_assoc] using tsum_nat_add_inv_sq_le_two_div (N + n) hM
    _ ≤ 2 := by
      have hsqrt_le : Real.sqrt (N + n : ℝ) ≤ (N + n : ℝ) := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ N + n by positivity)]
      have : Real.sqrt (N + n : ℝ) / (N + n : ℝ) ≤ 1 := by
        exact (div_le_one (by positivity)).2 hsqrt_le
      calc
        Real.sqrt (N + n : ℝ) * (2 / (N + n : ℝ)) =
            2 * (Real.sqrt (N + n : ℝ) / (N + n : ℝ)) := by ring
        _ ≤ 2 := by nlinarith

end

end ProofProject
