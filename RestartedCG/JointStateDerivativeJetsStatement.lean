module

public import Mathlib

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

/-- The two derivatives of the state Jacobian, with exactly the
joint Fréchet bounds of the original field. -/
def JointStateDerivativeJets : Prop :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z],
  ∀ (G : (ℝ × Z) → Z),
    let E := ℝ × Z
    let I := ContinuousLinearMap.inr ℝ ℝ Z
    ∃ (J : E → Z →L[ℝ] Z) (J₁ : E → E →L[ℝ] Z →L[ℝ] Z)
      (J₂ : E → E →L[ℝ] E →L[ℝ] Z →L[ℝ] Z),
      (∀ x, J x = (fderiv ℝ G x).comp I) ∧
      ∀ x D, 0 ≤ D → ContDiffAt ℝ 3 G x →
      (∀ k : ℕ, 1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k G x‖ ≤ D) →
      HasFDerivAt J (J₁ x) x ∧ HasFDerivAt J₁ (J₂ x) x ∧
      ‖J x‖ ≤ D ∧ ‖J₁ x‖ ≤ D ∧ (∀ v, ‖J₂ x v‖ ≤ D*‖v‖)

end ForsytheCG
