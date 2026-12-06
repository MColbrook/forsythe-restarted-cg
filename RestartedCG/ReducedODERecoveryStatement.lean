module

public import RestartedCG.ReducedODEStatement

@[expose] public section


namespace RestartedCG

open scoped BigOperators

/-- Pointwise reconstruction from the two reduced equations. The core
curve B already solves its forced equation, and u is a′/κ. The residual
between the logarithmic velocity and the recovered first-order law
satisfies the homogeneous equation. -/
def reducedODERecoveryStatement : Prop :=
  ∀ (n : ℕ) (t : ℝ) (a : ℝ → ℝ) (B : ℝ → (Fin n → ℝ))
    (rho : Fin 2 → ℝ → ℝ) (κ β : ℝ → ℝ)
    (A ell : Fin 2 → ℝ → ℝ) (v : ℝ → Fin n → ℝ)
    (V : Fin 2 → ℝ → Fin n → ℝ) (D : Fin 2 → (Fin n → ℝ) →L[ℝ] ℝ)
    (X : Fin 2 → ℝ → ℝ) (nodes : Fin 2 → ℝ)
    (κprime : ℝ) (ellPrime : Fin 2 → ℝ) (k₀ : ℝ) (k : Fin 2 → ℝ),
    let u : ℝ → ℝ := fun s ↦ deriv a s / κ (a s)
    let error : Fin 2 → ℝ → ℝ := fun h s ↦
      deriv (rho h) s - 2 - ell h (a s) * u s - D h (B s)
    κ (a t) ≠ 0 → (∀ h, nodes h ≠ a t) →
    HasDerivAt κ κprime (a t) →
    (∀ h, HasDerivAt (ell h) (ellPrime h) (a t)) →
    HasDerivAt a (deriv a t) t →
    κ (a t) ^ 2 * k₀ = κ (a t) * (κprime + β (a t)) →
    (∀ h, κ (a t) ^ 2 * k h =
      κ (a t) * ellPrime h + ell h (a t) * β (a t) + D h (v (a t))) →
    (∀ g, κ (a t) * A g (a t) = 2 * X g (a t)) →
    (∀ h g, D h (V g (a t)) + ell h (a t) * A g (a t) =
      2 * reducedDivDiff (X g) (a t) (nodes h)) →
    HasDerivAt (deriv a)
      (deriv a t + 2 * (∑ g : Fin 2, Real.exp (rho g t) * X g (a t)) +
        k₀ * (deriv a t) ^ 2) t →
    (∀ h, HasDerivAt (deriv (rho h))
      (deriv (rho h) t + 2 * ((∑ g : Fin 2,
        Real.exp (rho g t) * reducedDivDiff (X g) (a t) (nodes h)) - 1) +
        k h * (deriv a t) ^ 2) t) →
    HasDerivAt B (B t + (u t ^ 2) • v (a t) +
      ∑ g : Fin 2, Real.exp (rho g t) • V g (a t)) t →
    HasDerivAt u (u t + β (a t) * u t ^ 2 +
      ∑ g : Fin 2, A g (a t) * Real.exp (rho g t)) t ∧
    (∀ h, HasDerivAt (error h) (error h t) t)

end RestartedCG
