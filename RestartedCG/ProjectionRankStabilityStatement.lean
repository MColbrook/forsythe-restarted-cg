module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- Projections at operator-norm distance less than one have the same rank. -/
def ProjectionRankStability : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
    ∀ (P Q : E →L[ℂ] E), (∀ x, P (P x) = P x) → (∀ x, Q (Q x) = Q x) →
      ‖P-Q‖ < 1 → Module.finrank ℂ P.toLinearMap.range = Module.finrank ℂ Q.toLinearMap.range

end ForsytheCG
