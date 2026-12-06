module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- The integer period boundaries are strictly ordered and partition the tail when the first real
boundary gap is at least one. -/
def IntegerPeriodBoundaries : Prop :=
  ∀ (N : ℕ) (T : ℝ), 0 < T → 1 ≤ (N : ℝ) * (Real.exp T - 1) →
    let b := fun j : ℕ ↦ ⌊(N : ℝ) * Real.exp ((j : ℝ) * T)⌋₊
    b 0 = N ∧ StrictMono b ∧ ∀ n ≥ N, ∃ j, b j ≤ n ∧ n < b (j + 1)

end ForsytheCG
