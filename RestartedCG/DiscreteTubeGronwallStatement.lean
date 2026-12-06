module

public import Mathlib

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- Discrete Gronwall with a nonzero initial error and estimates valid
only as long as the error stays in a prescribed tube. -/
def DiscreteTubeGronwall : Prop :=
  ∀ (d h : ℕ → ℝ) (n : ℕ) (a D K T r : ℝ),
    0 ≤ a → 0 ≤ D → 0 ≤ K → 0 ≤ T →
    d 0 ≤ a → (∀ i < n, 0 ≤ h i) → (∑ i ∈ Finset.range n, h i) ≤ T →
    (a + D * T) * Real.exp (K * T) ≤ r →
    (∀ i < n, d i ≤ r → d (i + 1) ≤ (1 + K * h i) * d i + D * h i) →
    ∀ i ≤ n, d i ≤ (a + D * T) * Real.exp (K * T) ∧ d i ≤ r

end ForsytheCG
