module

public import Mathlib

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

/-- A positive coordinate with consecutive ratio tending to one dominates
every geometric error with base in [0, 1). Such an error preserves
positivity eventually. -/
def GeometricErrorPreservesPositivity : Prop :=
  ∀ (u : ℕ → ℝ) (θ : ℝ), 0 ≤ θ → θ < 1 → (∀ n, 0 < u n) →
    Tendsto (fun n ↦ u (n + 1) / u n) atTop (𝓝 1) →
    Tendsto (fun n ↦ θ ^ n / u n) atTop (𝓝 0) ∧
      ∀ (z : ℕ → ℝ) (C : ℝ), (∀ᶠ n in atTop, |z n - u n| ≤ C * θ ^ n) →
        ∀ᶠ n in atTop, 0 < z n

end ForsytheCG
