module

public import Mathlib

@[expose] public section


namespace RestartedCG

open MeasureTheory Set

/-- The periodic solution of x′ = x + f has the infinite-tail integral representation used for B. -/
def periodicTailStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ (f x : ℝ → E) (T : ℝ), 0 < T → Continuous f → Function.Periodic f T →
      Function.Periodic x T → (∀ t, HasDerivAt x (x t + f t) t) →
      ∀ t, IntegrableOn (fun s : ℝ ↦ Real.exp (-s) • f (t + s)) (Ioi 0) ∧
        x t = -(∫ s in Ioi (0 : ℝ), Real.exp (-s) • f (t + s))

end RestartedCG
