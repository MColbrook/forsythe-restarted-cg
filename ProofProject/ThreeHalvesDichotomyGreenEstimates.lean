module

public import ProofProject.ThreeHalvesDecayConvolution
public import ProofProject.QuadraticDichotomyGreenEstimates

@[expose] public section


/-!
# Three-halves-decay Green estimates from row bounds

This is the operator-level companion to the telescoping scalar estimates.
It is the scale used for the small linear variation of the Jacobian along the
periodic profile; the smaller quadratic remainder can be absorbed into the
same normalized forcing after increasing the starting index.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The forcing scale `1 / ((N+n) √(N+n))`. -/
def threeHalvesShiftScale (N : ℕ) : ℕ → ℝ :=
  fun n ↦ ((((N + n : ℕ) : ℝ) *
    Real.sqrt (((N + n : ℕ) : ℝ))))⁻¹

/-- Pointwise stable and terminal row bounds at three-halves decay. -/
structure ThreeHalvesDichotomyRowBounds
    (D : DiscreteDichotomyEvolution E) (N : ℕ) where
  stableConstant : NNReal
  terminalConstant : NNReal
  stable_norm : ∀ n k, k < n →
    ‖weightedDichotomyStableRow D (sqrtShiftWeight N)
        (threeHalvesShiftScale N) n k‖ ≤
      stableConstant *
        (Real.sqrt (((N + n : ℕ) : ℝ)))⁻¹ *
        (Real.sqrt (((N + k : ℕ) : ℝ)))⁻¹
  terminal_norm : ∀ n j,
    ‖weightedDichotomyTerminalRow D (sqrtShiftWeight N)
        (threeHalvesShiftScale N) n j‖ ≤
      terminalConstant * Real.sqrt (((N + n : ℕ) : ℝ)) *
        ((((N + n + j : ℕ) : ℝ) *
          Real.sqrt (((N + n + j : ℕ) : ℝ))))⁻¹

theorem ThreeHalvesDichotomyRowBounds.terminal_summable
    {D : DiscreteDichotomyEvolution E} {N : ℕ}
    (B : ThreeHalvesDichotomyRowBounds D N) (hN : 1 ≤ N) (n : ℕ) :
    Summable (fun j ↦
      ‖weightedDichotomyTerminalRow D (sqrtShiftWeight N)
        (threeHalvesShiftScale N) n j‖) := by
  have hM : 1 ≤ N + n := hN.trans (Nat.le_add_right N n)
  have hbase : Summable (fun j : ℕ ↦
      threeHalvesShiftScale N (n + j)) := by
    simpa [threeHalvesShiftScale, Nat.add_assoc] using
      summable_nat_add_inv_mul_sqrt (N + n) hM
  have hmajor : Summable (fun j : ℕ ↦
      (B.terminalConstant : ℝ) * Real.sqrt (((N + n : ℕ) : ℝ)) *
        threeHalvesShiftScale N (n + j)) :=
    hbase.mul_left ((B.terminalConstant : ℝ) *
      Real.sqrt (((N + n : ℕ) : ℝ)))
  exact hmajor.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _)
    (fun j ↦ by
      simpa [threeHalvesShiftScale, Nat.add_assoc] using
        B.terminal_norm n j)

theorem ThreeHalvesDichotomyRowBounds.stable_sum_le
    {D : DiscreteDichotomyEvolution E} {N : ℕ}
    (B : ThreeHalvesDichotomyRowBounds D N) (hN : 1 ≤ N) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      ‖weightedDichotomyStableRow D (sqrtShiftWeight N)
        (threeHalvesShiftScale N) n k‖) ≤ 3 * B.stableConstant := by
  calc
    (∑ k ∈ Finset.range n,
      ‖weightedDichotomyStableRow D (sqrtShiftWeight N)
        (threeHalvesShiftScale N) n k‖)
        ≤ ∑ k ∈ Finset.range n,
            (B.stableConstant : ℝ) *
              (Real.sqrt (((N + n : ℕ) : ℝ)))⁻¹ *
              (Real.sqrt (((N + k : ℕ) : ℝ)))⁻¹ := by
          apply Finset.sum_le_sum
          intro k hk
          exact B.stable_norm n k (Finset.mem_range.mp hk)
    _ = (B.stableConstant : ℝ) *
          ((Real.sqrt (((N + n : ℕ) : ℝ)))⁻¹ *
            (∑ k ∈ Finset.range n,
              (Real.sqrt (((N + k : ℕ) : ℝ)))⁻¹)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          ring
    _ ≤ (B.stableConstant : ℝ) * 3 := by
          gcongr
          exact inv_sqrt_mul_stable_threeHalves_sum_le_three N n hN
    _ = 3 * B.stableConstant := by ring

theorem ThreeHalvesDichotomyRowBounds.terminal_tsum_le
    {D : DiscreteDichotomyEvolution E} {N : ℕ}
    (B : ThreeHalvesDichotomyRowBounds D N) (hN : 1 ≤ N) (n : ℕ) :
    (∑' j,
      ‖weightedDichotomyTerminalRow D (sqrtShiftWeight N)
        (threeHalvesShiftScale N) n j‖) ≤ 4 * B.terminalConstant := by
  have hM : 1 ≤ N + n := hN.trans (Nat.le_add_right N n)
  have hbase : Summable (fun j : ℕ ↦
      threeHalvesShiftScale N (n + j)) := by
    simpa [threeHalvesShiftScale, Nat.add_assoc] using
      summable_nat_add_inv_mul_sqrt (N + n) hM
  have hmajor : Summable (fun j : ℕ ↦
      (B.terminalConstant : ℝ) * Real.sqrt (((N + n : ℕ) : ℝ)) *
        threeHalvesShiftScale N (n + j)) :=
    hbase.mul_left ((B.terminalConstant : ℝ) *
      Real.sqrt (((N + n : ℕ) : ℝ)))
  calc
    (∑' j,
      ‖weightedDichotomyTerminalRow D (sqrtShiftWeight N)
        (threeHalvesShiftScale N) n j‖)
        ≤ ∑' j,
            (B.terminalConstant : ℝ) * Real.sqrt (((N + n : ℕ) : ℝ)) *
              threeHalvesShiftScale N (n + j) := by
          exact (B.terminal_summable hN n).tsum_le_tsum
            (fun j ↦ by
              simpa [threeHalvesShiftScale, Nat.add_assoc] using
                B.terminal_norm n j) hmajor
    _ = (B.terminalConstant : ℝ) *
          (Real.sqrt (((N + n : ℕ) : ℝ)) *
            (∑' j, threeHalvesShiftScale N (n + j))) := by
          rw [tsum_mul_left]
          ring
    _ ≤ (B.terminalConstant : ℝ) * 4 := by
          gcongr
          simpa [threeHalvesShiftScale, Nat.add_assoc] using
            sqrt_mul_terminal_threeHalves_tsum_le_four N n hN
    _ = 4 * B.terminalConstant := by ring

/-- The checked three-halves row bounds give the uniform Green bound
`3 Cs + 4 Ct`. -/
def ThreeHalvesDichotomyRowBounds.estimates
    {D : DiscreteDichotomyEvolution E} {N : ℕ}
    (B : ThreeHalvesDichotomyRowBounds D N) (hN : 1 ≤ N) :
    WeightedDichotomyGreenEstimates D (sqrtShiftWeight N)
      (threeHalvesShiftScale N) where
  bound := 3 * B.stableConstant + 4 * B.terminalConstant
  terminal_summable_norm := B.terminal_summable hN
  row_norm_bound := fun n ↦ by
    calc
      (∑ k ∈ Finset.range n,
          ‖weightedDichotomyStableRow D (sqrtShiftWeight N)
            (threeHalvesShiftScale N) n k‖) +
          (∑' j,
            ‖weightedDichotomyTerminalRow D (sqrtShiftWeight N)
              (threeHalvesShiftScale N) n j‖)
          ≤ 3 * B.stableConstant + 4 * B.terminalConstant :=
            add_le_add (B.stable_sum_le hN n) (B.terminal_tsum_le hN n)
      _ = ((3 * B.stableConstant + 4 * B.terminalConstant : NNReal) : ℝ) := by
            norm_num

end

end ProofProject
