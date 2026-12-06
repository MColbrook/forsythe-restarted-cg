module

public import Mathlib

@[expose] public section


namespace RestartedCG

/-- Compose the two adjacent core factor-chart estimates. The one-step
normal coordinate identity factors its square by the original U². -/
def GenericCoreTwoChartRemainder : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E],
  ∀ (U₀ U₁ U₂ R₀ R₁ : ℝ) (B₀ B₁ B₂ V₀ V₁ : E),
    U₁ - U₀ = U₀^2 * R₀ → U₂ - U₁ = U₁^2 * R₁ →
    B₁ - B₀ = U₀^2 • V₀ → B₂ - B₁ = U₁^2 • V₁ →
    U₂ - U₀ = U₀^2 * (R₀ + (1+U₀*R₀)^2 * R₁) ∧
      B₂ - B₀ = U₀^2 • (V₀ + (1+U₀*R₀)^2 • V₁)

end RestartedCG
