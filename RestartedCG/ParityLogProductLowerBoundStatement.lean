module

public import Mathlib

@[expose] public section


open scoped BigOperators Topology

namespace RestartedCG

/-- A logarithmic weight sum nondecreasing every two steps yields
a positive eventual lower bound on its product on each parity. -/
def ParityLogProductLowerBound.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (a : ι → ℝ) (w : ℕ → ι → ℝ) (g : ℕ → ℝ),
    let B := fun n ↦ Real.log (g n) + ∑ i, a i * Real.log (w n i)
    (∀ n i, 0 < w n i) → (∀ n, 0 < g n) →
    (∃ N, ∀ n ≥ N, B n ≤ B (n + 2)) →
    ∀ p : ℕ, ∃ (c : ℝ) (N : ℕ), 0 < c ∧
      ∀ n ≥ N, c ≤ g (2 * n + p) * ∏ i, (w (2 * n + p) i) ^ (a i)

end RestartedCG
