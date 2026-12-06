module

public import Mathlib

@[expose] public section


open Filter Polynomial
open scoped Topology

namespace RestartedCG

/-- Continuity of polynomial evaluation when the degree is bounded,
the coefficients converge, and the evaluation point varies. -/
def BoundedDegreeRootLimit : Prop :=
  ∀ (d : ℕ) (p : ℕ → ℝ[X]) (q : ℝ[X]) (r : ℕ → ℝ) (x : ℝ),
    (∀ n, (p n).natDegree ≤ d) → q.natDegree ≤ d →
    (∀ j, Tendsto (fun n ↦ (p n).coeff j) atTop (𝓝 (q.coeff j))) →
    Tendsto r atTop (𝓝 x) →
    (∀ᶠ n in atTop, (p n).eval (r n) = 0) → q.IsRoot x

/-- The signs of the limiting quadratic determine one root in each
of the closed middle gaps of the ordered six-node support. -/
def SixNodeLimitQuadraticRoots : Prop :=
  ∀ (R : ℝ[X]) (e₂ e₃ e₄ e₅ : ℝ),
    IsMonicOfDegree R 2 → e₂ < e₃ → e₃ < e₄ → e₄ < e₅ →
    0 ≤ R.eval e₂ → R.eval e₃ ≤ 0 → R.eval e₄ ≤ 0 → 0 ≤ R.eval e₅ →
    ∃ ρ ∈ Set.Icc e₂ e₃, ∃ σ ∈ Set.Icc e₄ e₅,
      R = (X - C ρ) * (X - C σ)

/-- The common limit at adjacent restarts, with a unique root in the
closed gap, makes the increments of the selected roots tend to zero. -/
def AdjacentRootIncrements : Prop :=
  ∀ (p : ℕ → ℝ[X]) (r : ℕ → ℝ) (d : ℕ) (a b : ℝ),
    (∀ n, (p n).natDegree ≤ d) →
    (∀ n, r n ∈ Set.Icc a b) →
    (∀ n, (p n).IsRoot (r n)) →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (Q : ℝ[X]),
      StrictMono ψ ∧ Q.natDegree ≤ d ∧
      (∀ j, Tendsto (fun n ↦ (p (φ (ψ n))).coeff j) atTop (𝓝 (Q.coeff j))) ∧
      (∀ j, Tendsto (fun n ↦ (p (φ (ψ n) + 1)).coeff j) atTop (𝓝 (Q.coeff j))) ∧
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, Q.IsRoot x → Q.IsRoot y → x = y)) →
    Tendsto (fun n ↦ r (n + 1) - r n) atTop (𝓝 0)

end RestartedCG
