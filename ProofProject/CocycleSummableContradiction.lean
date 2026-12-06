module

public import ProofProject.CocycleContradiction

@[expose] public section


/-!
# Logarithmic cocycles with a summable one-sided error

The endpoint contradiction does not require eventual monotonicity.
It is enough that the negative part of each increment be bounded by a
summable nonnegative sequence. This version is useful for a moving factor
root: its one-dimensional Taylor remainder is bounded by a constant times
the square of the root shear, and that square is summable on the actual
completion tail.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators Topology

/-- A real sequence whose negative increments have a summable majorant has
no subsequence tending to `-∞`.

The proof adds the partial sums of the majorant.  The corrected sequence is
eventually nondecreasing, while the correction converges to a finite real
number. -/
theorem false_of_eventually_increment_ge_neg_summable_and_subseq_tendsto_atBot
    {J error : ℕ → ℝ} {phi : ℕ → ℕ}
    (herror : Summable error)
    (hincrement : ∀ᶠ n in atTop,
      -error n ≤ J (n + 1) - J n)
    (hphi : StrictMono phi)
    (hbot : Tendsto (fun n ↦ J (phi n)) atTop atBot) : False := by
  let partialSum : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, error k
  let corrected : ℕ → ℝ := fun n ↦ J n + partialSum n
  have hcorrectedIncrement : ∀ᶠ n in atTop,
      0 ≤ corrected (n + 1) - corrected n := by
    filter_upwards [hincrement] with n hn
    have hpartial : partialSum (n + 1) = partialSum n + error n := by
      simp [partialSum, Finset.sum_range_succ]
    dsimp only [corrected]
    rw [hpartial]
    linarith
  have hpartialTendsto : Tendsto partialSum atTop (nhds (∑' n, error n)) := by
    simpa [partialSum] using herror.hasSum.tendsto_sum_nat
  have hpartialSubseq : Tendsto (fun n ↦ partialSum (phi n)) atTop
      (nhds (∑' n, error n)) :=
    hpartialTendsto.comp hphi.tendsto_atTop
  have hcorrectedBot : Tendsto (fun n ↦ corrected (phi n)) atTop atBot := by
    have hsum := hbot.atBot_add hpartialSubseq
    simpa [corrected] using hsum
  exact false_of_eventually_nonneg_increment_and_subseq_tendsto_atBot
    hcorrectedIncrement hphi hcorrectedBot

end

end ProofProject
