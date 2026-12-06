module

public import Mathlib

@[expose] public section


open Set
open scoped ContDiff

namespace ForsytheCG

/-- Differentiating the actual joint equilibrium equation gives the
three right-hand-side bounds for continuation of the inverse Jacobian. -/
def EquilibriumBranchDifferentials : Prop :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z],
  ∀ (G : (ℝ × Z) → Z) (z z₁ z₂ : ℝ → Z) (U : Set ℝ) (D : ℝ),
    let I := ContinuousLinearMap.inr ℝ ℝ Z
    let c := fun q ↦ (q,z q)
    let v := fun q ↦ ((1 : ℝ),z₁ q)
    let J := fun q ↦ (fderiv ℝ G (c q)).comp I
    let J₁ := fun q ↦ ((fderiv ℝ (fderiv ℝ G) (c q)) (v q)).comp I
    IsOpen U → 0 ≤ D →
    (∀ q ∈ U, G (c q) = 0 ∧ ContDiffAt ℝ 2 G (c q) ∧
      HasDerivAt z (z₁ q) q ∧ HasDerivAt z₁ (z₂ q) q ∧
      ‖iteratedFDeriv ℝ 1 G (c q)‖ ≤ D ∧ ‖iteratedFDeriv ℝ 2 G (c q)‖ ≤ D) →
    ∀ q ∈ U, HasDerivAt J (J₁ q) q ∧ ‖J q (z₁ q)‖ ≤ D ∧
      ‖J₁ q‖ ≤ D*(1+‖z₁ q‖) ∧ ‖J q (z₂ q)‖ ≤ D*(1+‖z₁ q‖)^2

end ForsytheCG
