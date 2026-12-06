module

public import Mathlib

@[expose] public section


namespace ForsytheCG

open Set

/-- A continuous time-dependent linear system on a finite interval has
a solution differentiable through each endpoint. Uniqueness requires
only a continuous solution with the differential equation on the
interior. -/
def LinearODEFiniteInterval : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ (A : ℝ → E →L[ℝ] E) (S : ℝ) (x₀ : E), Continuous A → 0 < S →
      ∃ x : ℝ → E, Continuous x ∧ x 0 = x₀ ∧
        (∀ t ∈ Icc (0 : ℝ) S, HasDerivAt x (A t (x t)) t) ∧
        ∀ y : ℝ → E, ContinuousOn y (Icc 0 S) → y 0 = x₀ →
          (∀ t ∈ Ioo (0 : ℝ) S, HasDerivAt y (A t (y t)) t) →
          EqOn y x (Icc 0 S)

end ForsytheCG
