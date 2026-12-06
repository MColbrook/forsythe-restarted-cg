module

public import RestartedCG.ShadowingFixedPointStatement

@[expose] public section


namespace ForsytheCG

open Set

/-- Uniform variational estimates and bounded Green operators for all
phases of a finite-dimensional periodic linear equation. -/
def PeriodicVariationalEstimates : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (A : ℝ → E →L[ℝ] E) (T M : ℝ),
      Continuous A → Function.Periodic A T → 0 < T → 1 ≤ M →
      (∀ t, ‖A t‖ ≤ M) → (∀ s t, ‖A s - A t‖ ≤ M ^ 2 * |s - t|) →
      ∃ (ρ B D J Q : ℝ) (V : ℝ → ℝ → E →L[ℝ] E),
        Real.exp (-T) < ρ ∧ ρ < 1 ∧ 1 ≤ B ∧ 0 ≤ D ∧ 0 ≤ J ∧ 1 ≤ Q ∧
        ∀ φ ∈ Icc (0 : ℝ) T,
          V φ 0 = 1 ∧
          (∀ s ∈ Icc (0 : ℝ) (T + 1), ‖V φ s‖ ≤ B) ∧
          (∀ s ∈ Icc (0 : ℝ) (T + 1), ∀ t ∈ Icc (0 : ℝ) (T + 1),
            ‖V φ s - V φ t‖ ≤ D * |s - t|) ∧
          (∀ s ∈ Icc (0 : ℝ) (T + 1), ∀ h : ℝ, s + h ∈ Icc (0 : ℝ) (T + 1) →
            ‖V φ (s + h) - (1 + h • A (φ + s)) * V φ s‖ ≤ J * h ^ 2) ∧
          ∃ K : RestartedCG.ShadowingSequence E →L[ℝ] RestartedCG.ShadowingSequence E,
            ‖K‖ ≤ Q ∧
            ∀ f j, RestartedCG.shadowingCoordinate ρ (K f) (j + 1) -
                V φ T (RestartedCG.shadowingCoordinate ρ (K f) j) =
              RestartedCG.shadowingCoordinate ρ f j

end ForsytheCG
