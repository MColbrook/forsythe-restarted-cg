module

public import RestartedCG.GenericWeightedReturnFromAnalyticFactorsStatement
public import RestartedCG.AnalyticInsertionJetStatement

@[expose] public section


namespace RestartedCG

open Filter
open scoped Topology

/-- Weighted scaling at a core two-cycle. The pure-core factors are specified along E=0. The
external insertion is supplied through its actual first derivative, and each external mass
through its multiplicative factor. These hypotheses yield a uniform C¹ remainder estimate. -/
def GenericWeightedInsertionExpansion : Prop :=
  ∀ (m : ℕ) (q₀ : ℝ) (z₀ : GenericWeightedState m)
    (F : GenericWeightedPoint m × ℝ → GenericWeightedState m)
    (pure : GenericWeightedPoint m → ℝ × (Fin m → ℝ))
    (multiplier : GenericWeightedPoint m × ℝ → Fin 2 → ℝ)
    (g : ℝ × GenericWeightedState m → GenericWeightedState m),
    let base : GenericWeightedPoint m := ((q₀, z₀), 0)
    let scaled (x : GenericWeightedPoint m) := (x, x.2 ^ 2)
    let raw := F ∘ scaled
    AnalyticAt ℝ F (base, 0) → AnalyticAt ℝ pure base →
    AnalyticAt ℝ multiplier (base, 0) → AnalyticAt ℝ g (q₀, z₀) →
    (∀ᶠ x in 𝓝 base,
      (F (x, 0)).1 = x.1.2.1 + x.2 * (pure x).1 ∧
      (F (x, 0)).2.1 = x.2 • x.1.2.2.1 + x.2 ^ 2 • (pure x).2) →
    (∀ᶠ x in 𝓝 (base, (0 : ℝ)),
      ∀ h, (F x).2.2 h = x.2 * x.1.1.2.2.2 h * multiplier x h) →
    (∀ᶠ y in 𝓝 (q₀, z₀),
      (pure (y, 0)).1 = (g y).1 ∧
      (∀ j, HasDerivAt (fun r ↦ (F ((y, 0), r)).2.1 j)
        ((g y).2.1 j - (pure (y, 0)).2 j) 0) ∧
      (∀ h, multiplier ((y, 0), 0) h = 1 ∧
        ∃ Mdot : ℝ, HasDerivAt (fun t ↦ multiplier ((y, t), t^2) h) Mdot 0 ∧
          y.2.2.2 h * Mdot = (g y).2.2 h)) →
    ∃ (ρ C : ℝ) (N : ℕ), 0 < ρ ∧ 0 ≤ C ∧ 1 ≤ N ∧
      ∀ n ≥ N, ∀ y ∈ Metric.closedBall (q₀, z₀) ρ,
        AnalyticAt ℝ (genericWeightedDefect m raw g n) y ∧
        ‖genericWeightedDefect m raw g n y‖ ≤ C / (n : ℝ) ^ 2 ∧
        ‖fderiv ℝ (genericWeightedDefect m raw g n) y‖ ≤ C / (n : ℝ) ^ 2

end RestartedCG
