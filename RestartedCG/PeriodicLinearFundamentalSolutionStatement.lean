module

public import Mathlib

@[expose] public section


namespace ForsytheCG

open Set

/-- The fundamental solution of a periodic linear equation on two periods
and a surrounding time margin. It has a two-sided inverse, and its shift
by one period is right multiplication by the first monodromy. -/
def PeriodicLinearFundamentalSolution : Prop :=
  ∀ (B : Type) [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B],
    ∀ (A : ℝ → B) (T : ℝ), Continuous A → 0 < T → Function.Periodic A T →
      ∃ X Y : ℝ → B, Continuous X ∧ Continuous Y ∧ X 0 = 1 ∧ Y 0 = 1 ∧
        (∀ t ∈ Icc (0 : ℝ) (2 * T + 1), HasDerivAt X (A t * X t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) (2 * T + 1), HasDerivAt Y (-(Y t * A t)) t) ∧
        (∀ t ∈ Icc (0 : ℝ) (2 * T + 1), X t * Y t = 1 ∧ Y t * X t = 1) ∧
        ∀ t ∈ Icc (0 : ℝ) T, X (t + T) = X t * X T

end ForsytheCG
