module

public import RestartedCG.GenericWeightedReturnStatement
public import RestartedCG.AnalyticScaleDivisionStatement

@[expose] public section


namespace RestartedCG

open Filter Asymptotics
open scoped Topology

/-- The unscaled polynomial through the required orders in the scale. -/
noncomputable def genericWeightedRawLeading (m : ℕ)
    (g : ℝ × GenericWeightedState m → GenericWeightedState m)
    (x : GenericWeightedPoint m) : GenericWeightedState m :=
  let z := x.1.2
  let v := g x.1
  let t := x.2
  (z.1 + t * v.1, t • z.2.1 + t ^ 2 • v.2.1, t ^ 2 • z.2.2 + t ^ 3 • v.2.2)

/-- The pointwise orders in the three unscaled blocks imply an analytic
remainder and a common uniform `C¹` estimate for the rescaled return. -/
def genericWeightedReturnFromOrdersStatement : Prop :=
  ∀ (m : ℕ) (q₀ : ℝ) (z₀ : GenericWeightedState m)
    (raw : GenericWeightedPoint m → GenericWeightedState m)
    (g : ℝ × GenericWeightedState m → GenericWeightedState m),
    let base : GenericWeightedPoint m := ((q₀, z₀), 0)
    let defect := fun x ↦ raw x - genericWeightedRawLeading m g x
    let scale := 𝓝[≠] (0 : ℝ)
    AnalyticAt ℝ raw base → AnalyticAt ℝ g (q₀, z₀) →
    (∀ᶠ y in 𝓝 (q₀, z₀),
      ((fun t : ℝ ↦ (defect (y, t)).1) =O[scale] (fun t ↦ t ^ 2)) ∧
      (∀ j, (fun t : ℝ ↦ (defect (y, t)).2.1 j) =O[scale] (fun t ↦ t ^ 3)) ∧
      (∀ h, (fun t : ℝ ↦ (defect (y, t)).2.2 h) =O[scale] (fun t ↦ t ^ 4))) →
    ∃ (ρ C : ℝ) (N : ℕ), 0 < ρ ∧ 0 ≤ C ∧ 1 ≤ N ∧
      ∀ n ≥ N, ∀ y ∈ Metric.closedBall (q₀, z₀) ρ,
        AnalyticAt ℝ (genericWeightedDefect m raw g n) y ∧
        ‖genericWeightedDefect m raw g n y‖ ≤ C / (n : ℝ) ^ 2 ∧
        ‖fderiv ℝ (genericWeightedDefect m raw g n) y‖ ≤ C / (n : ℝ) ^ 2

end RestartedCG
