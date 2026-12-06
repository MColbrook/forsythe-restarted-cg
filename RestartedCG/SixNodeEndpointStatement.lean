module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Real.Basic

@[expose] public section


namespace RestartedCG

open Polynomial

/-- Each of the four endpoint weights vanishes precisely when its root reaches that endpoint. The
six nodes have indices 0 through 5. -/
def sixNodeEndpointStatement : Prop :=
  ∀ (e w : Fin 6 → ℝ) (D P : ℝ[X]) (h ρ σ : ℝ),
    StrictMono e → 0 < h → e 1 ≤ ρ → ρ ≤ e 2 → e 3 ≤ σ → σ ≤ e 4 →
    (∀ i, D.derivative.eval (e i) * P.eval (e i) ≠ 0) →
    (∀ i, w i = h * ((e i - ρ) * (e i - σ)) / (D.derivative.eval (e i) * P.eval (e i))) →
    (w 1 = 0 ↔ ρ = e 1) ∧ (w 2 = 0 ↔ ρ = e 2) ∧
    (w 3 = 0 ↔ σ = e 3) ∧ (w 4 = 0 ↔ σ = e 4)

end RestartedCG
