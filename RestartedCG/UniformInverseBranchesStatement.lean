module

public import Mathlib

@[expose] public section


open scoped NNReal

namespace ForsytheCG

/-- Uniform inverse branches along a compact set, with twice the uniform
bound on the inverse derivative. The neighbourhood is an open set of
possible centres in the domain of the original map. -/
def UniformLocalInverseBranches : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E],
    ∀ (f : E → E) (A : E → E ≃L[ℝ] E) (K : Set E) (M : NNReal),
      IsCompact K →
      (∀ p ∈ K, HasStrictFDerivAt f (A p : E →L[ℝ] E) p ∧
        ‖((A p).symm : E →L[ℝ] E)‖₊ ≤ M) →
      ∃ (U : Set E) (r : ℝ), IsOpen U ∧ K ⊆ U ∧ 0 < r ∧
        ∀ x ∈ U, ∃ inv : E → E, inv (f x) = x ∧
          (∀ y ∈ Metric.closedBall (f x) r, f (inv y) = y) ∧
          LipschitzOnWith (2 * M) inv (Metric.closedBall (f x) r)

end ForsytheCG
