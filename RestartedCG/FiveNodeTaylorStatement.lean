module

public import RestartedCG.FiveNodePotentialStatement
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


namespace RestartedCG

/-- A finite combination of values and, at a repeated node, the derivative.
The coefficients will be supplied by evaluation of the Hermite interpolant. -/
noncomputable def fiveNodeJetFunctional (S : Finset ℝ) (a : ℝ → ℝ) (b α : ℝ)
    (f : ℝ → ℝ) : ℝ :=
  (∑ x ∈ S, a x * f x) + b * deriv f α

/-- The two logarithmic terms in the five-node potential cancel to
quadratic order. At a repeated node the derivative of `Q` vanishes. -/
def FiveNodeTaylorCancellation : Prop :=
  ∀ (S : Finset ℝ) (a : ℝ → ℝ) (b α h g d : ℝ) (q Q : ℝ → ℝ),
    0 < h → 0 ≤ d → d ≤ 1 / 2 → Q g = -h → (∀ x ∈ S, Q x = h) →
    |(q g - Q g) / h| ≤ d → (∀ x ∈ S, |(q x - Q x) / h| ≤ d) →
    (b ≠ 0 → Q α = h ∧ |(q α - Q α) / h| ≤ d ∧
      HasDerivAt Q 0 α ∧
      ∃ q₁, HasDerivAt q q₁ α ∧ |q₁ / h| ≤ d) →
    fiveNodeJetFunctional S a b α (fun x ↦ (q x - Q x) / h) = (q g - Q g) / h →
    |fiveNodePotentialResidual (fiveNodeJetFunctional S a b α) h g q Q| ≤
      2 * (1 + (∑ x ∈ S, |a x|) + |b|) * d ^ 2

end RestartedCG
