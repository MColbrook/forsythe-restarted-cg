module

public import RestartedCG.EulerCorrectedStepStatement

@[expose] public section


namespace ForsytheCG

/-- Bounds for a finite Euler product and its inverse after extracting
the exponential of the total step. The correction and its inverse
have uniformly summable second-order errors. -/
def EulerProductEnvelope : Prop :=
  ∀ (A : Type) [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A],
    ∀ (B : A) (steps : List ℝ),
      (∀ t ∈ steps, 0 ≤ t ∧ t * ‖B‖ ≤ 1/2) →
      let V := (steps.map fun t ↦ (1 : A) + t • B).prod
      let s := steps.sum
      let q := (steps.map fun t ↦ (t * ‖B‖)^2).sum
      ∃ W : A, V*W = 1 ∧ W*V = 1 ∧
        ∀ P : A, ‖V * P‖ ≤ Real.exp (2*q) * ‖NormedSpace.exp (s • B) * P‖ ∧
          ‖W * P‖ ≤ Real.exp (4*q) * ‖NormedSpace.exp ((-s) • B) * P‖

end ForsytheCG
