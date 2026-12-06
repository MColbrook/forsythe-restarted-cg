module

public import RestartedCG.EquilibriumBranchDifferentialsStatement
public import RestartedCG.QuarticExampleEquilibriumStatement

@[expose] public section


open Set
open scoped ContDiff

namespace ForsytheCG

/-- Derivative bounds for a smooth equilibrium branch in terms of the inverse at the critical
point. -/
def PrescribedEquilibriumDataFromBranch : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (G : (ℝ × E) → E) (z : ℝ → E) (qstar : ℝ) (U : Set ℝ) (B₀ : E →L[ℝ] E),
    let D := supplementDyadic 3000010
    let P₀ := supplementDyadic 18100000
    let r := supplementDyadic (-350000000)
    let I := Icc (qstar-r) (qstar+r)
    let J := fun q ↦ (fderiv ℝ G (q,z q)).comp (ContinuousLinearMap.inr ℝ ℝ E)
    IsOpen U → I ⊆ U → ‖B₀‖ ≤ 7*P₀ → (∀ x, B₀ (J qstar x) = x) →
    (∀ q ∈ U, G (q,z q) = 0 ∧ ContDiffAt ℝ 2 G (q,z q) ∧
      AnalyticAt ℝ z q ∧ ‖iteratedFDeriv ℝ 1 G (q,z q)‖ ≤ D ∧
      ‖iteratedFDeriv ℝ 2 G (q,z q)‖ ≤ D) →
    ∃ (z₁ z₂ : ℝ → E) (J₁ : ℝ → E →L[ℝ] E),
      ∀ q ∈ I,
      HasDerivAt z (z₁ q) q ∧ HasDerivAt z₁ (z₂ q) q ∧ HasDerivAt J (J₁ q) q ∧
      ‖z₁ q‖ < supplementDyadic 21200000 ∧ ‖z₂ q‖ < supplementDyadic 64000000 ∧
      ‖J₁ q‖ < supplementDyadic 24200001

end ForsytheCG
