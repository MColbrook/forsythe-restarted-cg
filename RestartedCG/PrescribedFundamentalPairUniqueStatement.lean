module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section


namespace ForsytheCG

/-- The normalized fundamental solution and its inverse are unique along
the same real variational equation. -/
def PrescribedFundamentalPairUnique : Prop :=
  ∀ (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (A X₁ Y₁ X₂ Y₂ : ℝ → R),
    X₁ 0 = 1 → X₂ 0 = 1 →
    (∀ t, HasDerivAt X₁ (A t*X₁ t) t) →
    (∀ t, HasDerivAt X₂ (A t*X₂ t) t) →
    (∀ t, HasDerivAt Y₁ (-(Y₁ t*A t)) t) →
    (∀ t, X₁ t*Y₁ t = 1 ∧ Y₁ t*X₁ t = 1) →
    (∀ t, X₂ t*Y₂ t = 1) →
    X₁ = X₂ ∧ Y₁ = Y₂

end ForsytheCG
