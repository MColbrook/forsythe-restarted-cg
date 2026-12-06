module

public import RestartedCG.DualRootIsolationStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- Subsequence limits with a simple exterior nodal factor force a
sign change in every sufficiently isolated fixed exterior interval. -/
def ExteriorDualSignWindows : Prop :=
  ∀ (A : Finset ℝ) (p : ℕ → ℝ[X]) (a b c d : ℝ) (l r : ℝ → ℝ),
    (∀ n, (p n).natDegree ≤ A.card + 2) →
    (∀ g ∈ A, l g < g ∧ g < r g) →
    (∀ g ∈ A, ∀ q ∈ A, q ≠ g → q < l g ∨ r g < q) →
    (∀ g ∈ A, (r g < a ∨ b < l g) ∧ (r g < c ∨ d < l g)) →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (ρ σ : ℝ),
      StrictMono ψ ∧ ρ ∈ Set.Icc a b ∧ σ ∈ Set.Icc c d ∧
      ∀ j, Tendsto (fun n ↦ (p (φ (ψ n))).coeff j) atTop
        (𝓝 ((Lagrange.nodal A id * (X - C ρ) * (X - C σ)).coeff j))) →
    ∀ᶠ n in atTop, ∀ g ∈ A, (p n).eval (l g) * (p n).eval (r g) < 0

/-- On each middle gap a limiting polynomial with the exterior nodal
factor has just one root, including when that root is an endpoint. -/
def SixNodeGapLimitUniqueness : Prop :=
  ∀ (A : Finset ℝ) (a b c d ρ σ : ℝ),
    b < c → ρ ∈ Set.Icc a b → σ ∈ Set.Icc c d →
    (∀ g ∈ A, g ∉ Set.Icc a b ∧ g ∉ Set.Icc c d) →
    let Q := Lagrange.nodal A id * (X - C ρ) * (X - C σ)
    (∀ x ∈ Set.Icc a b, Q.IsRoot x ↔ x = ρ) ∧
    (∀ x ∈ Set.Icc c d, Q.IsRoot x ↔ x = σ)

end RestartedCG
