module

public import RestartedCG.DerivativeTubeContinuationStatement
public import RestartedCG.SupplementDyadicStatement

@[expose] public section


open Set

namespace ForsytheCG

/-- A finite-dimensional Neumann estimate in the norm of the underlying
operator. The inverse bound is evaluated with the actual perturbation. -/
def PerturbedFiniteInverse : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (A A₀ B₀ : E →L[ℝ] E) (c : ℝ), 0 < c → ‖B₀‖ ≤ c →
      (∀ x, B₀ (A₀ x) = x) → c * ‖A - A₀‖ < 1 →
      ∃ B : E →L[ℝ] E, (∀ x, B (A x) = x ∧ A (B x) = x) ∧
        ‖B‖ ≤ c / (1 - c * ‖A - A₀‖)

/-- The continuation and equilibrium derivative bounds in (S.6.10).
The differential identities are in the coordinates of the exact
equilibrium branch. The three right-hand-side bounds are the
joint derivatives of the rescaled vector field in the source proof. -/
def PrescribedEquilibriumContinuation : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (qstar : ℝ) (J J₁ : ℝ → E →L[ℝ] E) (B₀ : E →L[ℝ] E)
      (z₁ z₂ : ℝ → E),
      let P₀ := supplementDyadic 18100000
      let D := supplementDyadic 3000010
      let r := supplementDyadic (-350000000)
      let U := Icc (qstar-r) (qstar+r)
      ‖B₀‖ ≤ 7 * P₀ → (∀ x, B₀ (J qstar x) = x) →
      (∀ q ∈ U, HasDerivAt J (J₁ q) q) →
      (∀ q ∈ U, ‖J q (z₁ q)‖ ≤ D) →
      (∀ q ∈ U, ‖J₁ q‖ ≤ D * (1 + ‖z₁ q‖)) →
      (∀ q ∈ U, ‖J q (z₂ q)‖ ≤ D * (1 + ‖z₁ q‖) ^ 2) →
      ∀ q ∈ U, (∃ B : E →L[ℝ] E, (∀ x, B (J q x) = x ∧ J q (B x) = x) ∧ ‖B‖ < 14 * P₀) ∧
        ‖z₁ q‖ < supplementDyadic 21200000 ∧ ‖z₂ q‖ < supplementDyadic 64000000 ∧
        ‖J₁ q‖ < supplementDyadic 24200001

end ForsytheCG
