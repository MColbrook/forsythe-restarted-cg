module

public import Mathlib

@[expose] public section


open Filter
open scoped BigOperators Topology

namespace RestartedCG

/-- Omitted weights decay geometrically when their limiting squared
multipliers differ from one. A persistent weight tending to zero forces
its multiplier limit below one. -/
def GeometricOmittedWeightMass.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (w a : ℕ → ι → ℝ) (α : ι → ℝ),
    (∀ n i, 0 ≤ w n i) → (∀ n, (∑ i, w n i) = 1) →
    (∀ n i, w (n + 1) i = w n i * a n i) →
    (∀ i ∉ S,
      (∀ᶠ n in atTop, w n i = 0) ∨
      ((∀ n, 0 < w n i) ∧ Tendsto (fun n ↦ w n i) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ a n i) atTop (𝓝 (α i)) ∧ α i ≠ 1)) →
    ∃ (N : ℕ) (C θ : ℝ), 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ n, 0 ≤ 1 - (∑ i ∈ S, w (N + n) i) ∧
        1 - (∑ i ∈ S, w (N + n) i) ≤ C * θ ^ n

end RestartedCG
