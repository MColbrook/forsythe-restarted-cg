module

public import Mathlib

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

/-- If the positive distances to the endpoint satisfy the ratio inequality, a single strict drop
forces geometric decay. The positive sequence u models |K_k(alpha)|. Its asymptotic
multiplicative lower bound rules that decay out. Indices start at the first index of the fixed
gap. -/
def ExtremeRootDistanceLimit : Prop :=
  ∀ (d u : ℕ → ℝ) (C : ℝ),
    (∀ k, 0 < d k) → BddAbove (Set.range d) →
    (∀ k, 0 < u k) → 0 < C → (∀ k, u k ≤ C * d k) →
    (∀ k, d (k + 2) / d (k + 1) ≤ d (k + 1) / d k) →
    (∀ ρ : ℝ, ρ < 1 → ∀ᶠ k in atTop, ρ * u k ≤ u (k + 1)) →
    Monotone d ∧ ∃ l : ℝ, 0 < l ∧ Tendsto d atTop (𝓝 l)

end ForsytheCG
