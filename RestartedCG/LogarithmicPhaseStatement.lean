module

public import Mathlib

@[expose] public section


namespace RestartedCG

open Filter
open scoped Topology

/-- At logarithmic times log((N+k)/N), a coordinate tracking a continuous periodic profile has
each value of the profile as a subsequential limit. -/
def logarithmicPhaseAccumulationStatement : Prop :=
  ∀ (N : ℕ) (weight : ℕ → ℝ) (p : ℝ → ℝ) (T : ℝ),
    1 ≤ N → 0 < T → Continuous p → Function.Periodic p T →
    Tendsto (fun k : ℕ ↦ weight k - p (Real.log (((N + k : ℕ) : ℝ) / N))) atTop (𝓝 0) →
    ∀ φ : ℝ, ∃ index : ℕ → ℕ, Tendsto index atTop atTop ∧
      Tendsto (weight ∘ index) atTop (𝓝 (p φ))

end RestartedCG
