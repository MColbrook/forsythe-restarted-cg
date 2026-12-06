module

public import Mathlib

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- State and derivative errors over one period block. The derivative error in a single step is
bounded by terms of order step size squared and step size times the state error. -/
def DiscreteDerivativeErrorBound.{u} : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormOneClass A],
    ∀ (d h : ℕ → ℝ) (X Y D E : ℕ → A) (K J C₀ C₁ R T : ℝ) (n : ℕ),
      0 ≤ K → 0 ≤ J → 0 ≤ C₀ → 0 ≤ C₁ → 0 ≤ R → 0 ≤ T →
      d 0 = 0 → X 0 = 1 → Y 0 = 1 → (∀ i < n, 0 ≤ d i) →
      (∀ i < n, 0 ≤ h i ∧ h i ≤ R) →
      (∀ i < n, d (i + 1) ≤ (1 + K * h i) * d i + C₀ * (h i) ^ 2) →
      (∀ i < n, X (i + 1) = D i * X i ∧ Y (i + 1) = E i * Y i) →
      (∀ i < n, ‖D i‖ ≤ 1 + K * h i ∧ ‖E i‖ ≤ 1 + K * h i) →
      (∀ i < n, ‖D i - E i‖ ≤ C₁ * (h i) ^ 2 + J * h i * d i) →
      (∑ i ∈ Finset.range n, h i) ≤ T →
      let M := Real.exp (K * T)
      d n + ‖X n - Y n‖ ≤ (C₀ + M * C₁) * R * T * Real.exp ((K + M * J) * T)

end ForsytheCG
