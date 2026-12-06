module

public import Mathlib

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

/-- The ratio limit used in the five-node variational estimate. The
subsequence hypothesis gives the common nonzero limit of the two
consecutive dual evaluations on a further subsequence. -/
def FiveNodeRatioLimit : Prop :=
  ∀ (q H K Knext : ℕ → ℝ) (Q h : ℝ),
    h ≠ 0 →
    Tendsto q atTop (𝓝 Q) → Tendsto H atTop (𝓝 h) →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (L : ℝ),
      StrictMono ψ ∧ L ≠ 0 ∧
        Tendsto (fun n ↦ K (φ (ψ n))) atTop (𝓝 L) ∧
        Tendsto (fun n ↦ Knext (φ (ψ n))) atTop (𝓝 L)) →
    Tendsto (fun n ↦ q n * K n / (H n * Knext n)) atTop (𝓝 (Q / h))

end ForsytheCG