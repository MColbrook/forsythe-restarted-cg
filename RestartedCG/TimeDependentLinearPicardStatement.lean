module

public import ProofProject.ShortStepPicard

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The time-dependent linear Picard equation on the normalized interval
has a unique solution for each initial vector. No smallness bound on the
time-dependent coefficient is required. -/
def TimeDependentLinearPicard : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ (A : C(UnitTime, E →L[ℝ] E)) (x₀ : E),
      ∃! x : C(UnitTime, E), ∀ t : UnitTime,
        x t = x₀ + ∫ u in (0 : ℝ)..t.1, (extendUnitCurve A u) (extendUnitCurve x u)

end ForsytheCG
