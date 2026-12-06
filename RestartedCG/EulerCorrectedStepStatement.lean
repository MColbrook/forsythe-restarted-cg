module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- The exponential envelope in the algebra norm. -/
def BanachExponentialNorm : Prop :=
  ∀ (A : Type) [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A],
    ∀ x : A, ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖

/-- Factoring out the exact exponential of an Euler step leaves a
unit which differs from the identity quadratically in the step size.
The estimates also control the inverse factors used in S.7.7. -/
def EulerCorrectedStep : Prop :=
  ∀ (A : Type) [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A],
    ∀ (B : A) (t : ℝ), 0 ≤ t → t * ‖B‖ ≤ 1/2 →
      ∃ u : Aˣ, (u : A) = (1 + t • B) * NormedSpace.exp (t • (-B)) ∧
        Commute B (u : A) ∧ Commute B (↑u⁻¹ : A) ∧
        ‖(u : A) - 1‖ ≤ 2 * (t * ‖B‖)^2 ∧
        ‖(u : A)‖ ≤ Real.exp (2 * (t * ‖B‖)^2) ∧
        ‖(↑u⁻¹ : A)‖ ≤ Real.exp (4 * (t * ‖B‖)^2)

end ForsytheCG
