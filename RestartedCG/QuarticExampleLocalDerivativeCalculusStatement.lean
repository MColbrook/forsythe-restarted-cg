module

public import RestartedCG.QuarticExampleReciprocalDerivativesStatement
public import RestartedCG.QuarticExampleWeightedDerivativeStatement

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

/-- Weighted product estimate with local smoothness at a point. -/
def PrescribedLocalWeightedDerivativeProduct : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (x : E) (n : ℕ) (C₁ C₂ R₁ R₂ : ℝ),
    ContDiffAt ℝ n f x → ContDiffAt ℝ n g x →
    0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ R₁ → 0 ≤ R₂ →
    (∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ C₁ * R₁ ^ j) →
    (∀ j ≤ n, ‖iteratedFDeriv ℝ j g x‖ ≤ C₂ * R₂ ^ j) →
    ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun t ↦ f t * g t) x‖ ≤ C₁ * C₂ * (R₁ + R₂) ^ j

/-- The reciprocal composition bound with the constants used for the
signed Gram determinant. The input is the actual lower bound at the point. -/
def PrescribedLocalReciprocalComposition : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E),
    ContDiffAt ℝ 5 f x → supplementDyadic (-209) < |f x| →
    (∀ k ≤ 5, ‖iteratedFDeriv ℝ k f x‖ ≤ supplementDyadic 2800) →
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (fun t ↦ 1 / f t) x‖ ≤
      supplementDyadic 1269 * (supplementDyadic 2800) ^ k

end ForsytheCG