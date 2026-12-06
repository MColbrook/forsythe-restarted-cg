module

public import RestartedCG.QuarticExampleLiteralNewtonStatement

@[expose] public section


open MeasureTheory
open scoped ENNReal

namespace ForsytheCG

/-- A uniform pointwise bound on the period circle gives the exact
unnormalized (L^2) bound. -/
def PrescribedPeriodicL2Bound : Prop :=
  ∀ (Z : Type) [NormedAddCommGroup Z], ∀ (g : PrescribedStateL2 Z) (B : ℝ),
    0 ≤ B → (∀ᵐ θ ∂(volume : Measure PrescribedPeriodCircle), ‖g θ‖ ≤ B) →
    ‖g‖ ≤ Real.sqrt (2*Real.pi)*B

/-- The same estimate in operator norm, using the pointwise realization
of the derivative on a representative of the periodic profile. -/
def PrescribedPeriodicL2DerivativeDifference : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z],
  ∀ (L M : X →L[ℝ] PrescribedStateL2 Z) (A B : PrescribedPeriodCircle → X →L[ℝ] Z) (C : ℝ),
    0 ≤ C →
    (∀ v, (L v : PrescribedPeriodCircle → Z) =ᵐ[volume] fun θ ↦ A θ v) →
    (∀ v, (M v : PrescribedPeriodCircle → Z) =ᵐ[volume] fun θ ↦ B θ v) →
    (∀ᵐ θ ∂(volume : Measure PrescribedPeriodCircle), ‖A θ-B θ‖ ≤ C) →
      ‖L-M‖ ≤ Real.sqrt (2*Real.pi)*C

end ForsytheCG
