module

public import RestartedCG.GenericWeightedInsertionExpansionStatement

@[expose] public section


namespace RestartedCG

open Filter
open scoped Topology

/-- For an analytic physical return with its pure core identities and neutral
multipliers, construct the leading field from actual differentiation. -/
def WeightedJetsFromActualReturn : Prop :=
  ∀ (s : ℕ) (q₀ : ℝ) (z₀ : GenericWeightedState s)
    (F : GenericWeightedPoint s × ℝ → GenericWeightedState s)
    (pure : GenericWeightedPoint s → ℝ × (Fin s → ℝ))
    (M : GenericWeightedPoint s × ℝ → Fin 2 → ℝ),
    let base : GenericWeightedPoint s := ((q₀,z₀),0)
    let scale (x : GenericWeightedPoint s) : GenericWeightedPoint s × ℝ := (x,x.2^2)
    AnalyticAt ℝ F (base,0) → AnalyticAt ℝ pure base → AnalyticAt ℝ M (base,0) →
    (∀ᶠ x in 𝓝 base,
      (F (x,0)).1 = x.1.2.1+x.2*(pure x).1 ∧
      (F (x,0)).2.1 = x.2 • x.1.2.2.1+x.2^2 • (pure x).2) →
    (∀ᶠ x in 𝓝 (base,(0 : ℝ)), ∀ h, (F x).2.2 h = x.2*x.1.1.2.2.2 h*M x h) →
    (∀ᶠ y in 𝓝 (q₀,z₀), ∀ h, M ((y,0),0) h = 1) →
    ∃ g : ℝ × GenericWeightedState s → GenericWeightedState s,
      AnalyticAt ℝ g (q₀,z₀) ∧
      (∀ᶠ y in 𝓝 (q₀,z₀),
        (g y).1 = (pure (y,0)).1 ∧
        (∀ j, HasDerivAt (fun r ↦ (F ((y,0),r)).2.1 j) ((g y).2.1 j-(pure (y,0)).2 j) 0) ∧
        (∀ h, ∃ md : ℝ, HasDerivAt (fun t ↦ M (scale (y,t)) h) md 0 ∧
          (g y).2.2 h = y.2.2.2 h*md)) ∧
      ∃ (ρ C : ℝ) (N : ℕ), 0 < ρ ∧ 0 ≤ C ∧ 1 ≤ N ∧
        ∀ n ≥ N, ∀ y ∈ Metric.closedBall (q₀,z₀) ρ,
          AnalyticAt ℝ (genericWeightedDefect s (F ∘ scale) g n) y ∧
          ‖genericWeightedDefect s (F ∘ scale) g n y‖ ≤ C / (n : ℝ)^2 ∧
          ‖fderiv ℝ (genericWeightedDefect s (F ∘ scale) g n) y‖ ≤ C / (n : ℝ)^2

end RestartedCG
