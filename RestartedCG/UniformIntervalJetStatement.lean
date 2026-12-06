module

public import Mathlib

@[expose] public section


open Set MeasureTheory

namespace ForsytheCG

/-- Uniform pointwise derivative estimates pass through the unit ray
integral with their constants unchanged. -/
def UniformIntervalJet : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
  ∀ (S : Set X) (f : ℝ → X → Z) (L : ℝ → X → X →L[ℝ] Z) (C : ℝ),
    let F := fun x ↦ ∫ s in (0 : ℝ)..1, f s x
    let DF := fun x ↦ ∫ s in (0 : ℝ)..1, L s x
    Convex ℝ S → 0 ≤ C →
    (∀ x ∈ S, IntervalIntegrable (fun s ↦ f s x) volume 0 1 ∧
      IntervalIntegrable (fun s ↦ L s x) volume 0 1) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, HasFDerivWithinAt (f s) (L s x) S x) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, ∀ y ∈ S, ‖L s y-L s x‖ ≤ C*‖y-x‖) →
    (∀ x ∈ S, ∀ y ∈ S, ‖DF y-DF x‖ ≤ C*‖y-x‖) ∧
    (∀ x ∈ S, ∀ y ∈ S, ‖F y-F x-DF x (y-x)‖ ≤ C*‖y-x‖^2)

end ForsytheCG
