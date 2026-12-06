module

public import ProofProject.PolynomialDecayConvolution

@[expose] public section


/-!
# Quadratic-decay Green estimates from row bounds

This module gives the scalar convolution estimates into the exact input
structure used by the weighted Lyapunov--Perron theorem. The remaining
spectral specialization only has to bound each stable and terminal row.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Square-root output weight based at the physical index `N`. -/
def sqrtShiftWeight (N : ℕ) : ℕ → ℝ :=
  fun n ↦ Real.sqrt (((N + n : ℕ) : ℝ))

/-- Quadratic forcing scale based at the physical index `N`. -/
def quadraticShiftScale (N : ℕ) : ℕ → ℝ :=
  fun n ↦ ((((N + n : ℕ) : ℝ)) ^ 2)⁻¹

/-- Pointwise operator-row estimates needed for the quadratic Green kernel.
The constants are stored as nonnegative reals so the final bound can be used
directly by the bounded-sequence construction. -/
structure QuadraticDichotomyRowBounds
    (D : DiscreteDichotomyEvolution E) (N : ℕ) where
  stableConstant : NNReal
  terminalConstant : NNReal
  stable_norm : ∀ n k, k < n →
    ‖weightedDichotomyStableRow D (sqrtShiftWeight N)
        (quadraticShiftScale N) n k‖ ≤
      stableConstant * Real.sqrt (((N + n : ℕ) : ℝ)) *
        ((((N + n : ℕ) : ℝ))⁻¹ * (((N + k : ℕ) : ℝ))⁻¹)
  terminal_norm : ∀ n j,
    ‖weightedDichotomyTerminalRow D (sqrtShiftWeight N)
        (quadraticShiftScale N) n j‖ ≤
      terminalConstant * Real.sqrt (((N + n : ℕ) : ℝ)) *
        (((N + n + j : ℕ) : ℝ) ^ 2)⁻¹

theorem QuadraticDichotomyRowBounds.terminal_summable
    {D : DiscreteDichotomyEvolution E} {N : ℕ}
    (B : QuadraticDichotomyRowBounds D N) (n : ℕ) :
    Summable (fun j ↦
      ‖weightedDichotomyTerminalRow D (sqrtShiftWeight N)
        (quadraticShiftScale N) n j‖) := by
  have hbase : Summable (fun j : ℕ ↦
      (((N + n + j : ℕ) : ℝ) ^ 2)⁻¹) := by
    simpa only [Nat.add_assoc] using summable_nat_add_inv_sq (N + n)
  have hmajor : Summable (fun j : ℕ ↦
      (B.terminalConstant : ℝ) * Real.sqrt (((N + n : ℕ) : ℝ)) *
        (((N + n + j : ℕ) : ℝ) ^ 2)⁻¹) :=
    hbase.mul_left ((B.terminalConstant : ℝ) *
      Real.sqrt (((N + n : ℕ) : ℝ)))
  exact hmajor.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _)
    (fun j ↦ B.terminal_norm n j)

theorem QuadraticDichotomyRowBounds.stable_sum_le
    {D : DiscreteDichotomyEvolution E} {N : ℕ}
    (B : QuadraticDichotomyRowBounds D N) (hN : 1 ≤ N) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      ‖weightedDichotomyStableRow D (sqrtShiftWeight N)
        (quadraticShiftScale N) n k‖) ≤ 3 * B.stableConstant := by
  calc
    (∑ k ∈ Finset.range n,
      ‖weightedDichotomyStableRow D (sqrtShiftWeight N)
        (quadraticShiftScale N) n k‖)
        ≤ ∑ k ∈ Finset.range n,
            (B.stableConstant : ℝ) * Real.sqrt (((N + n : ℕ) : ℝ)) *
              ((((N + n : ℕ) : ℝ))⁻¹ * (((N + k : ℕ) : ℝ))⁻¹) := by
          apply Finset.sum_le_sum
          intro k hk
          exact B.stable_norm n k (Finset.mem_range.mp hk)
    _ = (B.stableConstant : ℝ) *
          (Real.sqrt (((N + n : ℕ) : ℝ)) *
            (∑ k ∈ Finset.range n,
              ((((N + n : ℕ) : ℝ))⁻¹ * (((N + k : ℕ) : ℝ))⁻¹))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          ring
    _ ≤ (B.stableConstant : ℝ) * 3 := by
          gcongr
          simpa only [Nat.cast_add] using
            sqrt_mul_stable_quadratic_sum_le_three N n hN
    _ = 3 * B.stableConstant := by ring

theorem QuadraticDichotomyRowBounds.terminal_tsum_le
    {D : DiscreteDichotomyEvolution E} {N : ℕ}
    (B : QuadraticDichotomyRowBounds D N) (hN : 1 ≤ N) (n : ℕ) :
    (∑' j,
      ‖weightedDichotomyTerminalRow D (sqrtShiftWeight N)
        (quadraticShiftScale N) n j‖) ≤ 2 * B.terminalConstant := by
  have hbase : Summable (fun j : ℕ ↦
      (((N + n + j : ℕ) : ℝ) ^ 2)⁻¹) := by
    simpa only [Nat.add_assoc] using summable_nat_add_inv_sq (N + n)
  have hmajor : Summable (fun j : ℕ ↦
      (B.terminalConstant : ℝ) * Real.sqrt (((N + n : ℕ) : ℝ)) *
        (((N + n + j : ℕ) : ℝ) ^ 2)⁻¹) :=
    hbase.mul_left ((B.terminalConstant : ℝ) *
      Real.sqrt (((N + n : ℕ) : ℝ)))
  calc
    (∑' j,
      ‖weightedDichotomyTerminalRow D (sqrtShiftWeight N)
        (quadraticShiftScale N) n j‖)
        ≤ ∑' j,
            (B.terminalConstant : ℝ) * Real.sqrt (((N + n : ℕ) : ℝ)) *
              (((N + n + j : ℕ) : ℝ) ^ 2)⁻¹ := by
          exact (B.terminal_summable n).tsum_le_tsum
            (fun j ↦ B.terminal_norm n j) hmajor
    _ = (B.terminalConstant : ℝ) *
          (Real.sqrt (((N + n : ℕ) : ℝ)) *
            (∑' j, (((N + n + j : ℕ) : ℝ) ^ 2)⁻¹)) := by
          rw [tsum_mul_left]
          ring
    _ ≤ (B.terminalConstant : ℝ) * 2 := by
          gcongr
          simpa only [Nat.cast_add] using
            sqrt_mul_terminal_quadratic_tsum_le_two N n hN
    _ = 2 * B.terminalConstant := by ring

/-- The checked row estimates produce a weighted Green kernel with the
explicit uniform bound `3 Cs + 2 Ct`. -/
def QuadraticDichotomyRowBounds.estimates
    {D : DiscreteDichotomyEvolution E} {N : ℕ}
    (B : QuadraticDichotomyRowBounds D N) (hN : 1 ≤ N) :
    WeightedDichotomyGreenEstimates D (sqrtShiftWeight N)
      (quadraticShiftScale N) where
  bound := 3 * B.stableConstant + 2 * B.terminalConstant
  terminal_summable_norm := B.terminal_summable
  row_norm_bound := fun n ↦ by
    calc
      (∑ k ∈ Finset.range n,
          ‖weightedDichotomyStableRow D (sqrtShiftWeight N)
            (quadraticShiftScale N) n k‖) +
          (∑' j,
            ‖weightedDichotomyTerminalRow D (sqrtShiftWeight N)
              (quadraticShiftScale N) n j‖)
          ≤ 3 * B.stableConstant + 2 * B.terminalConstant :=
            add_le_add (B.stable_sum_le hN n) (B.terminal_tsum_le hN n)
      _ = ((3 * B.stableConstant + 2 * B.terminalConstant : NNReal) : ℝ) := by
            norm_num

end

end ProofProject
