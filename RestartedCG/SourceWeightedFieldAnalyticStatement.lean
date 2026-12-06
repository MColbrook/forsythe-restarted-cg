module

public import RestartedCG.SourceWeightedExpansionStatement

@[expose] public section


open Polynomial
open scoped Topology
namespace RestartedCG

/-- The field is jointly analytic in the parameter and the rescaled state on the regular local
domain. -/
def SourceWeightedFieldAnalytic : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (Δ : ℝ → ℝ[X]) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ)
    (P Q : ℝ × ℝ → ℝ[X]) (F : RawRestartInput s → GenericWeightedState s)
    (M : RawRestartInput s → Fin 2 → ℝ) (y₀ : ℝ × GenericWeightedState s),
    SourceWeightedLocalData s hs Δ η c P Q F M y₀ →
    AnalyticAt ℝ (sourceWeightedRestartField s hs Δ η c P Q F) y₀

end RestartedCG
