module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import RestartedCG.SupplementDyadicStatement

@[expose] public section


open scoped BigOperators ContDiff

namespace ForsytheCG

/-- Weighted bounds on the derivatives of a product. The bound is used
for the entries of the parametric moment systems and the raw return. -/
def PrescribedWeightedDerivativeProduct : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (s : Set E) (x : E) (n : ℕ) (C₁ C₂ R₁ R₂ : ℝ),
    ContDiffOn ℝ n f s → ContDiffOn ℝ n g s → UniqueDiffOn ℝ s → x ∈ s →
    0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ R₁ → 0 ≤ R₂ →
    (∀ j ≤ n, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ C₁ * R₁ ^ j) →
    (∀ j ≤ n, ‖iteratedFDerivWithin ℝ j g s x‖ ≤ C₂ * R₂ ^ j) →
    ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j (fun t ↦ f t * g t) s x‖ ≤ C₁ * C₂ * (R₁ + R₂) ^ j

end ForsytheCG