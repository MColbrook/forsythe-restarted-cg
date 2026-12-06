module

public import RestartedCG.RootPairConvergenceStatement

@[expose] public section


open Filter
open scoped Topology

namespace RestartedCG

/-- The four exterior-node configurations in the six-node proof.
An absent outer gap gives the appropriate strict extreme-root limit.
A present outer gap gives the corresponding endpoint alternative. -/
def SixNodeRootCases : Prop :=
  ∀ (a b c d : ℝ) (ρ σ : ℕ → ℝ) (left right : Prop),
    let z := fun n ↦ (ρ n, σ n)
    a < b → c < d →
    (∀ n, ρ n ∈ Set.Icc a b ∧ σ n ∈ Set.Icc c d) →
    Tendsto (fun n ↦ dist (z (n + 1)) (z n)) atTop (𝓝 0) →
    (¬ left → ∃ r, a < r ∧ Tendsto ρ atTop (𝓝 r)) →
    (¬ right → ∃ s, s < d ∧ Tendsto σ atTop (𝓝 s)) →
    (∀ u : ℝ × ℝ, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (z ∘ φ) atTop (𝓝 u) →
      (left → u.1 = b ∨ u.2 = d) ∧ (right → u.1 = a ∨ u.2 = c)) →
    ∃ r s : ℝ, Tendsto ρ atTop (𝓝 r) ∧ Tendsto σ atTop (𝓝 s)

end RestartedCG
