module

public import ProofProject.AnalyticHadamardFirstDivisionAt

@[expose] public section


namespace RestartedCG

open Filter Asymptotics
open scoped Topology

/-- A pointwise weighted order along every nearby scale ray gives a joint
analytic factor of that order. The other variables are held fixed along
each ray, and the factor is analytic in all variables together. -/
def analyticScaleDivisionStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (m : ℕ) (f : E × ℝ → ℝ) (p₀ : E), AnalyticAt ℝ f (p₀, 0) →
      (∀ᶠ p in 𝓝 p₀, (fun t : ℝ ↦ f (p, t)) =O[𝓝[≠] (0 : ℝ)] (fun t ↦ t ^ m)) →
      ∃ g : E × ℝ → ℝ, AnalyticAt ℝ g (p₀, 0) ∧
        ∀ᶠ x in 𝓝 (p₀, (0 : ℝ)), f x = x.2 ^ m * g x

end RestartedCG
