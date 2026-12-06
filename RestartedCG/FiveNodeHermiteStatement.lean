module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section


namespace RestartedCG

open Polynomial Filter
open scoped Topology

/-- The interpolation sign at the sixth root, including repeated interpolation nodes. -/
def fiveNodeHermiteStatement : Prop :=
  ∀ (J : Finset ℝ) (α : ℝ) (ξ : ℝ → ℝ) (P : ℝ[X]),
    let D := Lagrange.nodal J id
    P.natDegree ≤ J.card →
    (∀ e ∈ J, ξ e = 0) → (∀ e ∈ J, P.eval e = ξ e) → P.eval α = ξ α →
    ContinuousAt ξ α → (α ∈ J → HasDerivAt ξ (P.derivative.eval α) α) →
    (∀ᶠ z in 𝓝[≠] α, ξ z / D.eval z ≤ 0) →
    ∃ c : ℝ, P = C c * D ∧ c ≤ 0 ∧
      Tendsto (fun z ↦ ξ z / D.eval z) (𝓝[≠] α) (𝓝 c) ∧
      (α ∈ J → D.derivative.eval α ≠ 0 ∧ c = P.derivative.eval α / D.derivative.eval α) ∧
      (α ∉ J → D.eval α ≠ 0 ∧ c = ξ α / D.eval α) ∧
      (∀ g, 0 ≤ D.eval g → P.eval g ≤ 0)

end RestartedCG
