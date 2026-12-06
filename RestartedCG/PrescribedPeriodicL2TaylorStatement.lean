module

public import RestartedCG.PrescribedPeriodicL2BoundsStatement

@[expose] public section


open MeasureTheory Set

namespace ForsytheCG

/-- A uniform pointwise Taylor remainder gives differentiability in the
actual unnormalized periodic (L^2) space, also on a closed ball. -/
def PrescribedPeriodicL2Taylor : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z],
  ∀ (S : Set X) (F : X → PrescribedStateL2 Z) (L : X → X →L[ℝ] PrescribedStateL2 Z)
    (f : X → PrescribedPeriodCircle → Z) (g : X → PrescribedPeriodCircle → X →L[ℝ] Z) (C : ℝ),
    0 ≤ C →
    (∀ x ∈ S, (F x : PrescribedPeriodCircle → Z) =ᵐ[volume] f x) →
    (∀ x ∈ S, ∀ v, (L x v : PrescribedPeriodCircle → Z) =ᵐ[volume] fun θ ↦ g x θ v) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ᵐ θ ∂(volume : Measure PrescribedPeriodCircle),
      ‖f y θ-f x θ-g x θ (y-x)‖ ≤ C*‖y-x‖^2) →
    (∀ x ∈ S, HasFDerivWithinAt F (L x) S x) ∧
    (∀ x ∈ S, ∀ y ∈ S, ‖F y-F x-L x (y-x)‖ ≤ Real.sqrt (2*Real.pi)*C*‖y-x‖^2)

end ForsytheCG
