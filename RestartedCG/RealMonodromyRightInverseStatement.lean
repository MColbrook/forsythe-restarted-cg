module

public import RestartedCG.ShadowingFixedPointStatement

@[expose] public section


namespace ForsytheCG

/-- Every real finite-dimensional monodromy has a bounded weighted right
inverse for the recurrence, with a rate above any prescribed lower rate
strictly below one. -/
def RealMonodromyRightInverse : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E],
    ∀ (L : E →L[ℝ] E) (α : ℝ), 0 ≤ α → α < 1 →
      ∃ (ρ : ℝ) (K : RestartedCG.ShadowingSequence E →L[ℝ] RestartedCG.ShadowingSequence E),
        α < ρ ∧ ρ < 1 ∧
        ∀ f j, RestartedCG.shadowingCoordinate ρ (K f) (j + 1) -
          L (RestartedCG.shadowingCoordinate ρ (K f) j) = RestartedCG.shadowingCoordinate ρ f j

/-- A conjugacy of period matrices transports a right inverse with
the expected product bound on its norm. -/
def ShadowingRightInverseConjugacy : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (A B L₀ L : E →L[ℝ] E) (ρ : ℝ)
      (K₀ : RestartedCG.ShadowingSequence E →L[ℝ] RestartedCG.ShadowingSequence E),
      (∀ x, A (B x) = x) → (∀ x, A (L₀ x) = L (A x)) →
      (∀ f j, RestartedCG.shadowingCoordinate ρ (K₀ f) (j + 1) -
        L₀ (RestartedCG.shadowingCoordinate ρ (K₀ f) j) = RestartedCG.shadowingCoordinate ρ f j) →
      ∃ K : RestartedCG.ShadowingSequence E →L[ℝ] RestartedCG.ShadowingSequence E,
        ‖K‖ ≤ ‖A‖ * ‖K₀‖ * ‖B‖ ∧
        ∀ f j, RestartedCG.shadowingCoordinate ρ (K f) (j + 1) -
          L (RestartedCG.shadowingCoordinate ρ (K f) j) = RestartedCG.shadowingCoordinate ρ f j

end ForsytheCG
