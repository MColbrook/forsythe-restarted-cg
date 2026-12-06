module

public import RestartedCG.PeriodicRayRealizationStatement

@[expose] public section


open MeasureTheory Set
open scoped ENNReal

namespace ForsytheCG

/-- The pointwise integral and its derivative lift to the exact
unnormalized periodic (L^2) residual. -/
def PeriodicRayL2Jet : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z],
  ∀ (S : Set X) (f : X → C(PrescribedPeriodCircle,Z))
    (g : X → PrescribedPeriodCircle → X →L[ℝ] Z) (C : ℝ),
    let F := fun x ↦ ContinuousMap.toLp 2 (volume : Measure PrescribedPeriodCircle) ℝ (f x)
    0 ≤ C →
    (∀ x ∈ S, ∃ M : ℝ, 0 ≤ M ∧ (∀ θ, ‖g x θ‖ ≤ M) ∧
      ∀ v, Continuous (fun θ ↦ g x θ v)) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ θ, ‖f y θ-f x θ-g x θ (y-x)‖ ≤ C*‖y-x‖^2) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ θ, ‖g y θ-g x θ‖ ≤ C*‖y-x‖) →
    ∃ L : X → X →L[ℝ] PrescribedStateL2 Z,
      (∀ x ∈ S, HasFDerivWithinAt F (L x) S x) ∧
      (∀ x ∈ S, ∀ y ∈ S, ‖L y-L x‖ ≤ (Real.sqrt (2*Real.pi)*C)*‖y-x‖)

end ForsytheCG
