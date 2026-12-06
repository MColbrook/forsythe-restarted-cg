module

public import RestartedCG.GenericWeightedReturnStatement

@[expose] public section


namespace RestartedCG

/-- The local uniform rescaled-return estimate implies a common constant
and starting index on every compact subset of the coordinate domain. -/
def GenericWeightedReturnCompactDomain : Prop :=
  ∀ (m : ℕ) (raw : GenericWeightedPoint m → GenericWeightedState m)
    (g : ℝ × GenericWeightedState m → GenericWeightedState m)
    (K : Set (ℝ × GenericWeightedState m)),
    IsCompact K →
    (∀ y ∈ K, ∃ (ρ C : ℝ) (N : ℕ), 0 < ρ ∧ 0 ≤ C ∧ 1 ≤ N ∧
      ∀ n ≥ N, ∀ z ∈ Metric.closedBall y ρ,
        AnalyticAt ℝ (genericWeightedDefect m raw g n) z ∧
        ‖genericWeightedDefect m raw g n z‖ ≤ C / (n : ℝ) ^ 2 ∧
        ‖fderiv ℝ (genericWeightedDefect m raw g n) z‖ ≤ C / (n : ℝ) ^ 2) →
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 1 ≤ N ∧
      ∀ n ≥ N, ∀ y ∈ K,
        AnalyticAt ℝ (genericWeightedDefect m raw g n) y ∧
        ‖genericWeightedDefect m raw g n y‖ ≤ C / (n : ℝ) ^ 2 ∧
        ‖fderiv ℝ (genericWeightedDefect m raw g n) y‖ ≤ C / (n : ℝ) ^ 2

end RestartedCG
