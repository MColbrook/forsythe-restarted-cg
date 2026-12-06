module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section


namespace RestartedCG

open Filter Set
open scoped Topology

/-- A sequence in a compact metric space with vanishing increments and
finitely many cluster points converges to one of them. -/
def compactFiniteClusterConvergenceStatement : Prop :=
  ∀ (E : Type) [MetricSpace E], ∀ (K F : Set E) (z : ℕ → E),
    IsCompact K → (∀ n, z n ∈ K) → F.Finite →
    Tendsto (fun n ↦ dist (z (n + 1)) (z n)) atTop (𝓝 0) →
    (∀ (u : E) (φ : ℕ → ℕ), StrictMono φ → Tendsto (z ∘ φ) atTop (𝓝 u) → u ∈ F) →
    ∃ u ∈ F, Tendsto z atTop (𝓝 u)

/-- Six-node case in which `G` meets both outer intervals. Every subsequential root limit
satisfies one of the two weight-vanishing conditions. -/
def sixNodeRootPairConvergenceStatement : Prop :=
  ∀ (e₂ e₃ e₄ e₅ : ℝ) (ρ σ : ℕ → ℝ),
    let z := fun n ↦ (ρ n, σ n)
    e₂ < e₃ → e₄ < e₅ → Bornology.IsBounded (range z) →
    Tendsto (fun n ↦ dist (z (n + 1)) (z n)) atTop (𝓝 0) →
    (∀ (u : ℝ × ℝ) (φ : ℕ → ℕ), StrictMono φ → Tendsto (z ∘ φ) atTop (𝓝 u) →
      (u.1 = e₃ ∨ u.2 = e₅) ∧ (u.1 = e₂ ∨ u.2 = e₄)) →
    ∃ u : ℝ × ℝ, (u = (e₃, e₄) ∨ u = (e₂, e₅)) ∧ Tendsto z atTop (𝓝 u) ∧
      Tendsto ρ atTop (𝓝 u.1) ∧ Tendsto σ atTop (𝓝 u.2)

end RestartedCG
