module

public import RestartedCG.PeriodicRayRealizationStatement

@[expose] public section


open MeasureTheory Set

namespace ForsytheCG

/-- The pointwise ray integrals have continuous profile representatives
and define a uniformly bounded family of pointwise derivatives. -/
def PeriodicRayProfiles : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
  ∀ (S : Set X) (f : X → PrescribedPeriodCircle → ℝ → Z)
    (L : X → PrescribedPeriodCircle → ℝ → X →L[ℝ] Z),
    (∀ x ∈ S, ContinuousOn (Function.uncurry (f x)) (univ ×ˢ Icc (0 : ℝ) 1)) →
    (∀ x ∈ S, ∀ v,
      ContinuousOn (Function.uncurry (fun θ s ↦ L x θ s v)) (univ ×ˢ Icc (0 : ℝ) 1)) →
    (∀ x ∈ S, ∀ θ, IntervalIntegrable (L x θ) volume 0 1) →
    (∀ x ∈ S, ∃ M : ℝ, 0 ≤ M ∧
      ∀ θ s, s ∈ Icc (0 : ℝ) 1 → ‖L x θ s‖ ≤ M) →
    ∃ (F : X → C(PrescribedPeriodCircle,Z)) (G : X → PrescribedPeriodCircle → X →L[ℝ] Z),
      (∀ x ∈ S, ∀ θ, F x θ = ∫ s in (0 : ℝ)..1, f x θ s) ∧
      (∀ x ∈ S, ∀ θ, G x θ = ∫ s in (0 : ℝ)..1, L x θ s) ∧
      (∀ x ∈ S, ∃ M : ℝ, 0 ≤ M ∧ (∀ θ, ‖G x θ‖ ≤ M) ∧
        ∀ v, Continuous (fun θ ↦ G x θ v))

end ForsytheCG
