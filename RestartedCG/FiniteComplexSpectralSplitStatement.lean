module

public import RestartedCG.PolynomialSpectralSplitStatement

@[expose] public section


namespace ForsytheCG

open Polynomial

/-- Finite-dimensional complex monodromy admits a polynomial spectral
split. The nonzero eigenvalues of the stable forward part and the outer
inverse belong to the prescribed factors. -/
def FiniteComplexSpectralSplitting.{u} : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E],
    ∀ (L : Module.End ℂ E) (α : ℝ), 0 ≤ α → α < 1 →
      ∃ (ρ : ℝ) (p q : ℂ[X]) (S : PolynomialSpectralSplit L p q),
        α < ρ ∧ ρ < 1 ∧
        (∀ μ ∈ spectrum ℂ (L * S.stable), μ = 0 ∨ p.IsRoot μ) ∧
        (∀ μ ∈ spectrum ℂ S.backward, μ = 0 ∨ q.IsRoot μ⁻¹) ∧
        (∀ μ, p.IsRoot μ → ‖μ‖ < ρ) ∧
        (∀ μ, q.IsRoot μ → ρ < ‖μ‖)

end ForsytheCG
