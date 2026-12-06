module

public import Mathlib

@[expose] public section


open Filter
open scoped BigOperators Topology

namespace ForsytheCG

/-- The extreme-root argument from a fixed gap and the Rayleigh inequality.
The hypotheses hold on the eventual tail in the application, after its first
index is reindexed to zero. The scalar u is the modulus of K_k at alpha. -/
def FixedGapExtremeRoot : Prop :=
  ∀
    (X : Finset ℝ) (μ : ℕ → ℝ → ℝ) (a u : ℕ → ℝ)
    (left α C : ℝ)
    (hgap : ∀ x ∈ X, x ≤ left ∨ α ≤ x)
    (hinside : ∀ n, left < a n ∧ a n < α)
    (hμ : ∀ n x, x ∈ X → 0 ≤ μ n x)
    (hmean : ∀ n, (∑ x ∈ X, μ n x * (x - a n)) = 0)
    (hden : ∀ n, 0 < ∑ x ∈ X, μ n x * ((x - a n) / (x - a (n + 1))) ^ 2)
    (hR : ∀ n,
      (∑ x ∈ X, μ n x * ((x - a n) ^ 2 / (x - a (n + 1)))) /
        (∑ x ∈ X, μ n x * ((x - a n) / (x - a (n + 1))) ^ 2) ≤
          a (n + 2) - a (n + 1))
    (hu : ∀ n, 0 < u n) (hC : 0 < C) (hub : ∀ n, u n ≤ C * (α - a n))
    (hlimit : Tendsto (fun n ↦ u (n + 1) / u n) atTop (𝓝 1)),
    Antitone a ∧ ∃ l : ℝ, l < α ∧ Tendsto a atTop (𝓝 l)

end ForsytheCG
