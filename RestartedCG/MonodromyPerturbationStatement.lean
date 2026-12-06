module

public import Mathlib

@[expose] public section


open Set

namespace ForsytheCG

/-- Variation of constants and the quantitative comparison of a
fundamental solution with the exponential of the constant generator. -/
def MonodromyPerturbation : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A],
    ∀ (J : A) (E X : ℝ → A) (T C ε : ℝ),
      0 ≤ T → 0 ≤ C → 0 ≤ ε → C * ε * T ≤ 1 / 2 →
      ContinuousOn E (Icc 0 T) → X 0 = 1 →
      (∀ t ∈ Icc 0 T, HasDerivAt X ((J + E t) * X t) t) →
      (∀ t ∈ Icc 0 T, ‖NormedSpace.exp (t • J)‖ ≤ C) →
      (∀ t ∈ Icc 0 T, ‖E t‖ ≤ ε) →
      (∀ t ∈ Icc 0 T,
        X t - NormedSpace.exp (t • J) =
          ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • J) * E s * X s) ∧
      (∀ t ∈ Icc 0 T, ‖X t‖ ≤ 2 * C) ∧
      ‖X T - NormedSpace.exp (T • J)‖ ≤ 2 * C ^ 2 * ε * T

end ForsytheCG
