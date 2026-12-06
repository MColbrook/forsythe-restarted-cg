module

public import Mathlib

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- Discrete Gronwall bound for Euler errors in one period block, with R the reciprocal of the
initial index. -/
def DiscreteFlowErrorBound : Prop :=
  ∀ (d h : ℕ → ℝ) (K C R T : ℝ) (n : ℕ),
    0 ≤ K → 0 ≤ C → 0 ≤ R → 0 ≤ T →
    d 0 = 0 →
    (∀ i < n, 0 ≤ h i ∧ h i ≤ R) →
    (∀ i < n, d (i + 1) ≤ (1 + K * h i) * d i + C * (h i) ^ 2) →
    (∑ i ∈ Finset.range n, h i) ≤ T →
    d n ≤ C * R * T * Real.exp (K * T)

end ForsytheCG
