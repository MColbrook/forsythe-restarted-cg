module

public import RestartedCG.FiveNodeInterpolantStatement

@[expose] public section


open Polynomial Filter
open scoped Topology

namespace RestartedCG

/-- The coefficient estimate in (2.5) gives the quadratic remainder in
the five-node logarithmic potential for the actual Hermite interpolant. -/
def FiveNodePotentialError : Prop :=
  ∀ (J : Finset ℝ) (α g h M : ℝ) (Q : ℝ[X]) (q : ℕ → ℝ[X]) (H : ℕ → ℝ),
    J.card = 5 → 0 < h → 0 ≤ M → Q.eval g = -h →
    (∀ x ∈ insert α J, Q.eval x = h) → (α ∈ J → Q.derivative.eval α = 0) →
    Tendsto H atTop (𝓝 h) →
    (∀ᶠ k in atTop, H k ≤ h ∧ (q k - Q).natDegree ≤ 5 ∧
      ∀ i : ℕ, |(q k - Q).coeff i| ≤ M * (h - H k)) →
    ∃ (I : (ℝ → ℝ) → ℝ[X]) (a : ℝ → ℝ) (b C : ℝ), 0 ≤ C ∧
      (∑ x ∈ insert α J, a x) = 1 ∧
      (∀ f, (I f).natDegree ≤ 5 ∧ (∀ x ∈ insert α J, (I f).eval x = f x) ∧
        (α ∈ J → (I f).derivative.eval α = deriv f α) ∧
        (I f).eval g = fiveNodeJetFunctional (insert α J) a b α f) ∧
      (∀ᶠ k in atTop,
        |fiveNodePotentialResidual (fun f ↦ (I f).eval g) h g (q k).eval Q.eval| ≤
          C * (h - H k) ^ 2)

end RestartedCG
