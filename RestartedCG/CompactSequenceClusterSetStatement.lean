module

public import Mathlib

@[expose] public section


open Filter Set
open scoped Topology

namespace RestartedCG

/-- The cluster set of a sequence in a compact set is compact, is
approached by the sequence, and consists of its subsequential limits. -/
def CompactSequenceClusterSet.{u} : Prop :=
  ∀ (E : Type u) [MetricSpace E] (x : ℕ → E) (S : Set E),
    IsCompact S → (∀ n, x n ∈ S) →
    let K := {p | MapClusterPt p atTop x}
    IsCompact K ∧ K.Nonempty ∧ K ⊆ S ∧
    (∀ U, IsOpen U → K ⊆ U → ∀ᶠ n in atTop, x n ∈ U) ∧
    (∀ p, p ∈ K ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 p)) ∧
    (∀ (f : E → ℝ) (c : ℝ), Continuous f → (∀ p ∈ K, f p = c) →
      Tendsto (f ∘ x) atTop (𝓝 c))

end RestartedCG
