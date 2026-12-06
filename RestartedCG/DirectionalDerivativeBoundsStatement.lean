module

public import Mathlib

@[expose] public section


open Set

namespace ForsytheCG

/-- A bound on each second directional derivative on unit directions
implies the operator-norm Lipschitz bound for the first differential. -/
def DirectionalDerivativeBounds : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z],
  ∀ (S : Set X) (L : X → X →L[ℝ] Z) (K : X → X → X →L[ℝ] Z) (C : ℝ),
    Convex ℝ S → 0 ≤ C →
    (∀ x ∈ S, ∀ u, ‖u‖ ≤ 1 →
      HasFDerivWithinAt (fun y ↦ L y u) (K x u) S x) →
    (∀ x ∈ S, ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖K x u v‖ ≤ C) →
    ∀ x ∈ S, ∀ y ∈ S, ‖L y-L x‖ ≤ C*‖y-x‖

end ForsytheCG
