module

public import Mathlib

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

/-- The monic cubic product minus its common core value has one
remaining real linear factor on a five-node core. -/
def FiveNodeProductFactor : Prop :=
  ∀ (J : Finset ℝ) (Pe Po : ℝ[X]) (h : ℝ),
    J.card = 5 → IsMonicOfDegree Pe 3 → IsMonicOfDegree Po 3 →
    (∀ x ∈ J, Pe.eval x * Po.eval x = h) →
    ∃ α : ℝ, Pe * Po - C h = Lagrange.nodal J id * (X - C α)

end RestartedCG
