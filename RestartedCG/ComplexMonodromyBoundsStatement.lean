module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- The complete spectral split and geometric estimates for a complex
finite-dimensional monodromy. The cut radius is picked above the
prescribed rate and below one. -/
def ComplexMonodromyBounds : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E],
    ∀ (L : E →L[ℂ] E) (α : ℝ), 0 ≤ α → α < 1 →
      ∃ (P Q U : E →L[ℂ] E) (ρ θ C : ℝ),
        α < ρ ∧ ρ < 1 ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 ≤ C ∧
        (∀ x, P x + Q x = x) ∧ (∀ x, Q (Q x) = Q x) ∧
        (∀ x, L (U x) = Q x) ∧ (∀ x, Q (U x) = U x) ∧
        (∀ (n : ℕ) x, ‖(L ^ n) (P x)‖ ≤ C * ρ * (ρ * θ) ^ n * ‖x‖) ∧
        (∀ (n : ℕ) x, ‖(U ^ (n + 1)) (Q x)‖ ≤ C * (θ / ρ) ^ n * ‖x‖)

end ForsytheCG
