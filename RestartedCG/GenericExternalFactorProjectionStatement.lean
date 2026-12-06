module

public import RestartedCG.GenericCoreDivisionStatement

@[expose] public section


namespace RestartedCG

open Polynomial

/-- Recovery of the two scalar derivatives from the nodal product
variation, and the combined external multiplier coefficient. -/
def GenericExternalFactorProjection : Prop :=
  ∀ (s : ℕ) (ξ : Fin (s + 2) → ℝ) (S V : ℝ[X])
    (a c Cg dC dU : ℝ) (A : ℝ → ℝ),
    let Δ := Lagrange.nodal Finset.univ ξ
    let dd := corePolynomialDividedDifference Δ a
    Function.Injective ξ → Δ.eval a ≠ 0 → c ≠ 0 →
    (∀ i, ξ i ≠ a) →
    S = C dC + Δ * V + C dU * dd →
    (∀ i, S.eval (ξ i) = Cg + A a * dd.eval (ξ i)) →
    dC = Cg ∧ dU = A a ∧
      ∀ h, h ≠ a →
        S.eval h = -(Cg + (Δ.eval h * A h - Δ.eval a * A a) / (h-a)) →
        (-2 / c) * (Δ.eval h * V.eval h + 2*dC) + (-2/c) * dd.eval h * dU =
          2 * ((Δ.eval h * A h / c - Δ.eval a * A a / c) / (h-a))

end RestartedCG
