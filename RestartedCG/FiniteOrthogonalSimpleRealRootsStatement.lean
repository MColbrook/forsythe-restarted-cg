module

public import RestartedCG.DualRootIsolationStatement

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

/-- A monic orthogonal polynomial on a positive finite support
has as many distinct real roots as its degree. Each root is
strictly between two points of that support. -/
def FiniteOrthogonalSimpleRealRoots : Prop :=
  ∀ (S : Finset ℝ) (w : ℝ → ℝ) (K : ℝ[X]) (d : ℕ),
    IsMonicOfDegree K d → d < S.card → (∀ x ∈ S, 0 < w x) →
    (∀ q : ℝ[X], q.natDegree < d → (∑ x ∈ S, w x * (K * q).eval x) = 0) →
    ∃ T : Finset ℝ, T.card = d ∧ K = ∏ x ∈ T, (X - C x) ∧
      (∀ x, K.IsRoot x ↔ x ∈ T) ∧
      (∀ x ∈ T, ∃ a ∈ S, ∃ b ∈ S, a < x ∧ x < b) ∧
      (∀ x ∈ T, ∀ y ∈ T, x < y → ∃ z ∈ S, x < z ∧ z < y)

end RestartedCG
