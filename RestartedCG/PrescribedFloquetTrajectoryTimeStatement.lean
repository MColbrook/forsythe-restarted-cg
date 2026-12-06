module

public import RestartedCG.SupplementDyadicStatement
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section


namespace ForsytheCG

/-- The state-box bounds give the derivative of the variational
coefficient and the quadratic time defect of the centre orbit. -/
def PrescribedFloquetTrajectoryTime : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (G : E → E) (DG : E → E →L[ℝ] E) (D₂G : E → E →L[ℝ] (E →L[ℝ] E))
      (γ : ℝ → E) (T : ℝ),
      let D := supplementDyadic 3000000
      let A (t : ℝ) := DG (γ t)
      let A₁ (t : ℝ) := D₂G (γ t) (G (γ t))
      Function.Periodic γ T →
      (∀ t, HasDerivAt γ (G (γ t)) t) →
      (∀ t, HasFDerivAt G (DG (γ t)) (γ t) ∧ HasFDerivAt DG (D₂G (γ t)) (γ t)) →
      (∀ t, ‖G (γ t)‖ ≤ D ∧ ‖DG (γ t)‖ ≤ D ∧ ‖D₂G (γ t)‖ ≤ D) →
      Function.Periodic A T ∧
      (∀ t, HasDerivAt A (A₁ t) t ∧ ‖A t‖ ≤ D ∧ ‖A₁ t‖ ≤ supplementDyadic 6000000) ∧
      (∀ t u : ℝ, 0 ≤ u → ‖γ t + u • G (γ t) - γ (t + u)‖ ≤ D ^ 2 * u ^ 2)

end ForsytheCG
