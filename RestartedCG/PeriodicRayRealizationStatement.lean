module

public import RestartedCG.PrescribedPeriodicL2TaylorStatement

@[expose] public section


open MeasureTheory Set
open scoped ENNReal

namespace ForsytheCG

/-- Integrating a jointly continuous profile on the unit interval
leaves a continuous function of the circle coordinate. -/
def ContinuousUnitIntervalProfile : Prop :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z],
  ∀ f : PrescribedPeriodCircle → ℝ → Z,
    ContinuousOn (Function.uncurry f) (univ ×ˢ Icc (0 : ℝ) 1) →
    Continuous (fun θ ↦ ∫ s in (0 : ℝ)..1, f θ s)

/-- A continuous family of pointwise linear maps induces the actual
bounded linear map into periodic (L^2). -/
def PrescribedPeriodicL2LinearRealization : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z],
  ∀ (A : PrescribedPeriodCircle → X →L[ℝ] Z) (M : ℝ),
    0 ≤ M → (∀ θ, ‖A θ‖ ≤ M) → (∀ v, Continuous (fun θ ↦ A θ v)) →
    ∃ L : X →L[ℝ] PrescribedStateL2 Z,
      ∀ v, (L v : PrescribedPeriodCircle → Z) =ᵐ[volume] fun θ ↦ A θ v

end ForsytheCG
