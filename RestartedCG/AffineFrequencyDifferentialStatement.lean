module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- The linear-profile term in the angular differential equation
contributes the derivative Lipschitz constant two. -/
def AffineFrequencyDifferential : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y],
  ∀ (ν : X →L[ℝ] ℝ) (V₁ : X →L[ℝ] Y) (V₀ : Y) (ω : ℝ),
    let F := fun x ↦ (ω+ν x) • (V₀+V₁ x)
    let D := fun x ↦ (ω+ν x) • V₁ + ν.smulRight (V₀+V₁ x)
    ‖ν‖ ≤ 1 → ‖V₁‖ ≤ 1 →
    (∀ x, HasFDerivAt F (D x) x) ∧ (∀ x y, ‖D y-D x‖ ≤ 2*‖y-x‖)

end ForsytheCG
