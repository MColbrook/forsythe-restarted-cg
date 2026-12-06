module

public import ProofProject.AnalyticHadamardFirstDivisionAt
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


namespace RestartedCG

open Filter
open scoped Topology

/-- An analytic insertion splits off the face value with an analytic
coefficient. Its face value is the directional derivative of the raw map. -/
def AnalyticInsertionJet : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (F : E × ℝ → ℝ) (p₀ : E), AnalyticAt ℝ F (p₀, 0) →
    ∃ J : E × ℝ → ℝ,
      AnalyticAt ℝ J (p₀, 0) ∧
      (∀ᶠ x in 𝓝 (p₀, (0 : ℝ)), F x = F (x.1, 0) + x.2 * J x) ∧
      (∀ᶠ p in 𝓝 p₀, HasDerivAt (fun r ↦ F (p, r)) (J (p, 0)) 0)

end RestartedCG
