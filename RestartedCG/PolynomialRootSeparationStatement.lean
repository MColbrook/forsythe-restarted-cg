module

public import Mathlib

@[expose] public section


namespace ForsytheCG

open Polynomial

/-- A monic complex characteristic polynomial can be split on either side
of some circle with radius between the prescribed lower rate and one.
The outer factor is coprime to X, so the outer part has an inverse. -/
def PolynomialRootSeparation : Prop :=
  ∀ (f : ℂ[X]) (α : ℝ), 0 ≤ α → α < 1 → f.Monic →
    ∃ (ρ : ℝ) (p q : ℂ[X]),
      α < ρ ∧ ρ < 1 ∧ p.Monic ∧ q.Monic ∧ f = p * q ∧
      IsCoprime p q ∧ IsCoprime X q ∧
      (∀ z, p.IsRoot z → ‖z‖ < ρ) ∧
      (∀ z, q.IsRoot z → ρ < ‖z‖)

end ForsytheCG
