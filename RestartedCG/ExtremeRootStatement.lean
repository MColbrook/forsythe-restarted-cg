module

public import Mathlib

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- The finite Rayleigh-quotient step. Here a, b and c are the extreme roots at three successive
iterations, and alpha is the right endpoint of the fixed spectral gap. -/
def ExtremeRootRayleighStep : Prop :=
  ∀ (X : Finset ℝ) (μ : ℝ → ℝ) (a b c α : ℝ),
    a < α → b < α →
    (∀ x ∈ X, b ≠ x) →
    (∀ x ∈ X, 0 ≤ μ x) →
    (∀ x ∈ X, 0 ≤ (x - a) / (x - b)) →
    (∀ x ∈ X, 0 ≤ (x - α) / (x - b)) →
    (∑ x ∈ X, μ x * (x - a)) = 0 →
    0 < (∑ x ∈ X, μ x * ((x - a) / (x - b)) ^ 2) →
    (∑ x ∈ X, μ x * ((x - a) ^ 2 / (x - b))) /
        (∑ x ∈ X, μ x * ((x - a) / (x - b)) ^ 2) ≤ c - b →
    (α - c) / (α - b) ≤ (α - b) / (α - a)

end ForsytheCG
