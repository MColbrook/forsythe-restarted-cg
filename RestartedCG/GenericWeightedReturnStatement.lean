module

public import ProofProject.AnalyticUniformC1Tube

@[expose] public section


namespace RestartedCG

open scoped Topology

abbrev GenericWeightedState (m : ℕ) := ℝ × (Fin m → ℝ) × (Fin 2 → ℝ)
abbrev GenericWeightedPoint (m : ℕ) := (ℝ × GenericWeightedState m) × ℝ

/-- Rescale the output at index `n+1`. The raw update is applied to inputs
already scaled at index `n`. The middle block comprises `U` and the
coefficients of `b-b*`, while the last block comprises the physical masses. -/
noncomputable def genericWeightedReturn (m : ℕ)
    (raw : GenericWeightedPoint m → GenericWeightedState m) (n : ℕ)
    (x : GenericWeightedPoint m) : GenericWeightedState m :=
  let y := raw x
  let next : ℝ := (n : ℝ) + 1
  (y.1, next • y.2.1, next ^ 2 • y.2.2)

/-- The leading field after the two normalizations at the new index. -/
noncomputable def genericWeightedLeading (m : ℕ)
    (g : ℝ × GenericWeightedState m → GenericWeightedState m)
    (y : ℝ × GenericWeightedState m) : GenericWeightedState m :=
  let v := g y
  (v.1, y.2.2.1 + v.2.1, (2 : ℝ) • y.2.2.2 + v.2.2)

/-- The defect after subtraction of the identity and the leading field. -/
noncomputable def genericWeightedDefect (m : ℕ)
    (raw : GenericWeightedPoint m → GenericWeightedState m)
    (g : ℝ × GenericWeightedState m → GenericWeightedState m) (n : ℕ)
    (y : ℝ × GenericWeightedState m) : GenericWeightedState m :=
  genericWeightedReturn m raw n (y, (n : ℝ)⁻¹) -
    (y.2 + (n : ℝ)⁻¹ • genericWeightedLeading m g y)

/-- The weighted Taylor expansion for an arbitrary jointly analytic parameter family. The
hypotheses are the three exact weighted remainders for the unscaled return, expressed with
`t=1/n`. The theorem adds the normalization terms `u,B,2e`, and gives a common analytic value
and derivative remainder bound in the parameter, state, and real scale. -/
def genericWeightedReturnStatement : Prop :=
  ∀ (m : ℕ) (q₀ : ℝ) (z₀ : GenericWeightedState m)
    (raw r : GenericWeightedPoint m → GenericWeightedState m)
    (g : ℝ × GenericWeightedState m → GenericWeightedState m),
    let base : GenericWeightedPoint m := ((q₀, z₀), 0)
    AnalyticAt ℝ r base → AnalyticAt ℝ g (q₀, z₀) →
    (∀ᶠ x : GenericWeightedPoint m in 𝓝 base,
      let z := x.1.2
      let t := x.2
      let v := g x.1
      raw x = (z.1 + t * v.1 + t ^ 2 * (r x).1,
        t • z.2.1 + t ^ 2 • v.2.1 + t ^ 3 • (r x).2.1,
        t ^ 2 • z.2.2 + t ^ 3 • v.2.2 + t ^ 4 • (r x).2.2)) →
    ∃ (R : GenericWeightedPoint m → GenericWeightedState m) (ρ C : ℝ),
      0 < ρ ∧ 0 ≤ C ∧ AnalyticAt ℝ R base ∧
      (∀ x ∈ Metric.closedBall base ρ, AnalyticAt ℝ R x ∧ ‖R x‖ ≤ C ∧ ‖fderiv ℝ R x‖ ≤ C) ∧
      ∀ᶠ x : GenericWeightedPoint m in 𝓝 base, ∀ n : ℕ, 1 ≤ n → x.2 = (n : ℝ)⁻¹ →
        let z := x.1.2
        let v := g x.1
        genericWeightedReturn m raw n x = z + x.2 •
          (v.1, z.2.1 + v.2.1, (2 : ℝ) • z.2.2 + v.2.2) + x.2 ^ 2 • R x

/-- A single parameter-state neighborhood and a single tail bound suffice
for the value and first derivative estimate in the generic Taylor step. -/
def genericWeightedReturnCommonDomainStatement : Prop :=
  ∀ (m : ℕ) (q₀ : ℝ) (z₀ : GenericWeightedState m)
    (raw r : GenericWeightedPoint m → GenericWeightedState m)
    (g : ℝ × GenericWeightedState m → GenericWeightedState m),
    let base : GenericWeightedPoint m := ((q₀, z₀), 0)
    AnalyticAt ℝ r base → AnalyticAt ℝ g (q₀, z₀) →
    (∀ᶠ x : GenericWeightedPoint m in 𝓝 base,
      let z := x.1.2
      let t := x.2
      let v := g x.1
      raw x = (z.1 + t * v.1 + t ^ 2 * (r x).1,
        t • z.2.1 + t ^ 2 • v.2.1 + t ^ 3 • (r x).2.1,
        t ^ 2 • z.2.2 + t ^ 3 • v.2.2 + t ^ 4 • (r x).2.2)) →
    ∃ (ρ C : ℝ) (N : ℕ), 0 < ρ ∧ 0 ≤ C ∧ 1 ≤ N ∧
      ∀ n ≥ N, ∀ y ∈ Metric.closedBall (q₀, z₀) ρ,
        AnalyticAt ℝ (genericWeightedDefect m raw g n) y ∧
        ‖genericWeightedDefect m raw g n y‖ ≤ C / (n : ℝ) ^ 2 ∧
        ‖fderiv ℝ (genericWeightedDefect m raw g n) y‖ ≤ C / (n : ℝ) ^ 2

end RestartedCG
