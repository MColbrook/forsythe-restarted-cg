module

public import RestartedCG.ReducedODERecoveryStatement

@[expose] public section


namespace RestartedCG

open scoped BigOperators

/-- Periodic reconstruction of the first-order system from the reduced
equations, with the masses given by exponentiating the logarithmic variables. -/
def reducedODEPeriodicStatement : Prop :=
  ∀ (n : ℕ) (T : ℝ) (a : ℝ → ℝ) (rho : Fin 2 → ℝ → ℝ)
    (κ β : ℝ → ℝ) (A ell : Fin 2 → ℝ → ℝ) (v : ℝ → Fin n → ℝ)
    (V : Fin 2 → ℝ → Fin n → ℝ) (D : Fin 2 → (Fin n → ℝ) →L[ℝ] ℝ)
    (X : Fin 2 → ℝ → ℝ) (nodes : Fin 2 → ℝ)
    (κprime : ℝ → ℝ) (ellPrime : Fin 2 → ℝ → ℝ)
    (k₀ : ℝ → ℝ) (k : Fin 2 → ℝ → ℝ),
    let u : ℝ → ℝ := fun t ↦ deriv a t / κ (a t)
    let e : Fin 2 → ℝ → ℝ := fun h t ↦ Real.exp (rho h t)
    let L : ℝ → Fin n → ℝ := fun t ↦
      u t ^ 2 • v (a t) + ∑ g : Fin 2, e g t • V g (a t)
    0 < T → Function.Periodic a T → (∀ h, Function.Periodic (rho h) T) →
    Continuous v → (∀ g, Continuous (V g)) →
    (∀ t, κ (a t) ≠ 0) → (∀ t h, nodes h ≠ a t) →
    (∀ t, HasDerivAt κ (κprime (a t)) (a t)) →
    (∀ t h, HasDerivAt (ell h) (ellPrime h (a t)) (a t)) →
    Differentiable ℝ a → (∀ h, Differentiable ℝ (rho h)) →
    (∀ t, κ (a t) ^ 2 * k₀ (a t) = κ (a t) * (κprime (a t) + β (a t))) →
    (∀ t h, κ (a t) ^ 2 * k h (a t) =
      κ (a t) * ellPrime h (a t) + ell h (a t) * β (a t) + D h (v (a t))) →
    (∀ t g, κ (a t) * A g (a t) = 2 * X g (a t)) →
    (∀ t h g, D h (V g (a t)) + ell h (a t) * A g (a t) =
      2 * reducedDivDiff (X g) (a t) (nodes h)) →
    (∀ t, HasDerivAt (deriv a)
      (deriv a t + 2 * (∑ g : Fin 2, e g t * X g (a t)) + k₀ (a t) * (deriv a t) ^ 2) t) →
    (∀ t h, HasDerivAt (deriv (rho h))
      (deriv (rho h) t + 2 * ((∑ g : Fin 2,
        e g t * reducedDivDiff (X g) (a t) (nodes h)) - 1) + k h (a t) * (deriv a t) ^ 2) t) →
    Function.Periodic u T ∧ (∀ h, Function.Periodic (e h) T) ∧
    (∀ h t, 0 < e h t) ∧
    ∃! B : ℝ → Fin n → ℝ, Function.Periodic B T ∧ ∀ t,
      HasDerivAt a (κ (a t) * u t) t ∧
      HasDerivAt u (u t + β (a t) * u t ^ 2 + ∑ g : Fin 2, A g (a t) * e g t) t ∧
      HasDerivAt B (B t + L t) t ∧
      (∀ h, HasDerivAt (e h) (e h t * (2 + ell h (a t) * u t + D h (B t))) t)

end RestartedCG
