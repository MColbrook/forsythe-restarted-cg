module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- The fundamental operator and its inverse solve the actual linear
variational equations at every real time. -/
def GlobalLinearFundamental : Prop :=
  ∀ (B : Type) [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B],
  ∀ A : ℝ → B, Continuous A →
    ∃ X Y : ℝ → B, X 0 = 1 ∧ Y 0 = 1 ∧
      (∀ t, HasDerivAt X (A t * X t) t) ∧
      (∀ t, HasDerivAt Y (-(Y t * A t)) t) ∧
      ∀ t, X t * Y t = 1 ∧ Y t * X t = 1

end ForsytheCG
