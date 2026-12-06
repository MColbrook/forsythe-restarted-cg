module

public import RestartedCG.FiveNodeTaylorStatement
public import RestartedCG.FiveNodeHermiteStatement

@[expose] public section


open Polynomial

namespace RestartedCG

/-- The degree-five interpolant on five distinct nodes and one further
node, using the first derivative when the further node repeats. -/
def FiveNodeInterpolant : Prop :=
  ∀ (J : Finset ℝ) (α g : ℝ), J.card = 5 →
    ∃ (I : (ℝ → ℝ) → ℝ[X]) (S : Finset ℝ) (a : ℝ → ℝ) (b : ℝ),
      S = insert α J ∧ (α ∉ J → b = 0) ∧
      (∀ f, (I f).natDegree ≤ 5 ∧
        (∀ x ∈ S, (I f).eval x = f x) ∧
        (α ∈ J → (I f).derivative.eval α = deriv f α) ∧
        (I f).eval g = fiveNodeJetFunctional S a b α f) ∧
      (∀ P : ℝ[X], P.natDegree ≤ 5 → I P.eval = P)

end RestartedCG
