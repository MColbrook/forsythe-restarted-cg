module

public import RestartedCG.GenericWeightedReturnStatement
public import ProofProject.AnalyticHadamardFirstDivisionAt

@[expose] public section


namespace RestartedCG

open Filter
open scoped Topology

/-- The three analytic weighted factors of the raw return give the
uniform rescaled expansion once their values on the scale-zero face
have been identified. -/
def GenericWeightedReturnFromAnalyticFactors : Prop :=
  ∀ (m : ℕ) (q₀ : ℝ) (z₀ : GenericWeightedState m)
    (raw factors : GenericWeightedPoint m → GenericWeightedState m)
    (g : ℝ × GenericWeightedState m → GenericWeightedState m),
    let base : GenericWeightedPoint m := ((q₀, z₀), 0)
    AnalyticAt ℝ factors base → AnalyticAt ℝ g (q₀, z₀) →
    (∀ᶠ y in 𝓝 (q₀, z₀), factors (y, 0) = g y) →
    (∀ᶠ x : GenericWeightedPoint m in 𝓝 base,
      let z := x.1.2
      let t := x.2
      let v := factors x
      raw x = (z.1 + t * v.1, t • z.2.1 + t ^ 2 • v.2.1, t ^ 2 • z.2.2 + t ^ 3 • v.2.2)) →
    ∃ (ρ C : ℝ) (N : ℕ), 0 < ρ ∧ 0 ≤ C ∧ 1 ≤ N ∧
      ∀ n ≥ N, ∀ y ∈ Metric.closedBall (q₀, z₀) ρ,
        AnalyticAt ℝ (genericWeightedDefect m raw g n) y ∧
        ‖genericWeightedDefect m raw g n y‖ ≤ C / (n : ℝ) ^ 2 ∧
        ‖fderiv ℝ (genericWeightedDefect m raw g n) y‖ ≤ C / (n : ℝ) ^ 2

end RestartedCG
