module

public import Mathlib

@[expose] public section


namespace RestartedCG

open Filter
open scoped BigOperators

/-- The divided difference \([a,h]X\) in the reduced field. -/
noncomputable def reducedDivDiff (X : ℝ → ℝ) (a h : ℝ) : ℝ :=
  (X h - X a) / (h - a)

/-- Differentiation of the logarithmic form of G yields the second-order
equations (neg-force), assuming the two forcing identities (neg-A) and
(neg-T) at the state considered. The fixed linear maps D are the
functionals on the core-coordinate vector B. -/
def reducedODEEliminationStatement : Prop :=
  ∀ (n : ℕ) (t : ℝ) (a u : ℝ → ℝ) (B : ℝ → (Fin n → ℝ))
    (rho : Fin 2 → ℝ → ℝ) (κ β : ℝ → ℝ)
    (A ell : Fin 2 → ℝ → ℝ) (v : ℝ → Fin n → ℝ)
    (V : Fin 2 → ℝ → Fin n → ℝ) (D : Fin 2 → (Fin n → ℝ) →L[ℝ] ℝ)
    (X : Fin 2 → ℝ → ℝ) (nodes : Fin 2 → ℝ)
    (κprime : ℝ) (ellPrime : Fin 2 → ℝ),
    κ (a t) ≠ 0 → (∀ h, nodes h ≠ a t) →
    HasDerivAt κ κprime (a t) →
    (∀ h, HasDerivAt (ell h) (ellPrime h) (a t)) →
    (∀ᶠ s in nhds t, HasDerivAt a (κ (a s) * u s) s) →
    HasDerivAt u (u t + β (a t) * u t ^ 2 +
      ∑ g : Fin 2, A g (a t) * Real.exp (rho g t)) t →
    HasDerivAt B (B t + (u t ^ 2) • v (a t) +
      ∑ g : Fin 2, Real.exp (rho g t) • V g (a t)) t →
    (∀ h, ∀ᶠ s in nhds t,
      HasDerivAt (rho h) (2 + ell h (a s) * u s + D h (B s)) s) →
    (∀ g, κ (a t) * A g (a t) = 2 * X g (a t)) →
    (∀ h g, D h (V g (a t)) + ell h (a t) * A g (a t) =
      2 * reducedDivDiff (X g) (a t) (nodes h)) →
    ∃ k₀ : ℝ, ∃ k : Fin 2 → ℝ,
      κ (a t) ^ 2 * k₀ = κ (a t) * (κprime + β (a t)) ∧
      (∀ h, κ (a t) ^ 2 * k h =
        κ (a t) * ellPrime h + ell h (a t) * β (a t) + D h (v (a t))) ∧
      HasDerivAt (deriv a)
        (deriv a t + 2 * (∑ g : Fin 2, Real.exp (rho g t) * X g (a t)) +
          k₀ * (deriv a t) ^ 2) t ∧
      (∀ h, HasDerivAt (deriv (rho h))
        (deriv (rho h) t + 2 * ((∑ g : Fin 2,
          Real.exp (rho g t) * reducedDivDiff (X g) (a t) (nodes h)) - 1) +
          k h * (deriv a t) ^ 2) t)

end RestartedCG
