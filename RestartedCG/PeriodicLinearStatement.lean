module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- The forcing and the positive period determine the eliminated B component uniquely among
periodic solutions. -/
def PeriodicLinearUniqueness : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (f x y : ℝ → E) (T : ℝ),
      0 < T → Function.Periodic x T → Function.Periodic y T →
      (∀ t, HasDerivAt x (x t + f t) t) →
      (∀ t, HasDerivAt y (y t + f t) t) →
      x = y

/-- Existence and uniqueness of the periodic B component for continuous
periodic forcing in a complete real normed space. -/
def PeriodicLinearSolution : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ (f : ℝ → E) (T : ℝ), 0 < T → Continuous f →
      Function.Periodic f T →
      ∃! x : ℝ → E, Function.Periodic x T ∧
        ∀ t, HasDerivAt x (x t + f t) t

end ForsytheCG
