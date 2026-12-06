module

public import ProofProject.GeneralCoefficientStep

@[expose] public section


open scoped BigOperators
open ProofProject

namespace RestartedCG

/-- Two-step identities for signed unit residual coordinates. The monic
moment conditions at the first step give the first moment of the two-step
product, while one sign factor per restart cancels in their product. -/
def SpectralSignedChordIdentity.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (s : ℕ) (x η₀ η₁ η₂ : ι → ℝ)
    (a₀ a₁ : Fin s → ℝ) (H₀ H₁ : ℝ),
    0 < H₀ → 0 < H₁ →
    (∑ i, η₀ i ^ 2) = 1 → (∑ i, η₂ i ^ 2) = 1 →
    H₀ = (∑ i, η₀ i ^ 2 * generalMonicEval s a₀ (x i) ^ 2) →
    (∀ j : Fin s, (∑ i, η₀ i ^ 2 * generalMonicEval s a₀ (x i) * x i ^ (j : ℕ)) = 0) →
    (∀ i, η₁ i = (((-1 : ℝ) ^ s * generalMonicEval s a₀ (x i)) / √H₀) * η₀ i) →
    (∀ i, η₂ i = (((-1 : ℝ) ^ s * generalMonicEval s a₁ (x i)) / √H₁) * η₁ i) →
    (∀ i, η₂ i =
      (generalMonicEval s a₀ (x i) * generalMonicEval s a₁ (x i) / √(H₀ * H₁)) * η₀ i) ∧
    (∑ i, η₂ i * η₀ i) = √(H₀ / H₁) ∧
    (∑ i, (η₂ i - η₀ i) ^ 2) = 2 * (1 - √(H₀ / H₁))

end RestartedCG
