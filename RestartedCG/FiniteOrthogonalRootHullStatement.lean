module

public import Mathlib

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

/-- Every real root of a monic orthogonal polynomial lies between any
lower and upper bounds on its positive finite support. -/
def FiniteOrthogonalRootHull : Prop :=
  ∀ (S : Finset ℝ) (w : ℝ → ℝ) (K : ℝ[X]) (d : ℕ) (a b r : ℝ),
    IsMonicOfDegree K d → d < S.card → (∀ x ∈ S, 0 < w x) →
    (∀ q : ℝ[X], q.natDegree < d → (∑ x ∈ S, w x * (K * q).eval x) = 0) →
    (∀ x ∈ S, a ≤ x ∧ x ≤ b) → K.IsRoot r → a ≤ r ∧ r ≤ b

end RestartedCG
