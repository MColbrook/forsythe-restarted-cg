module
public import Krylov.NormalOperatorContract

/-! First-cycle termination in terms of the grade of the initial residual. -/
@[expose] public section
noncomputable section
open Polynomial
namespace ForsytheKrylov.NormalLowGradeContract
open NormalOperatorContract
attribute [local instance] NormalOperatorContract.specFin NormalOperatorContract.activeFin

def FirstCycle : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : IsStarNormal A) (_ : IsUnit A) (s : ℕ)
    (r : ℕ → E) (p : ℕ → ℂ[X]),
    (∀ k, (p k).degree ≤ s ∧ (p k).eval 0 = 1 ∧
      (∀ q : ℂ[X], q.degree ≤ s → q.eval 0 = 1 →
        ‖aeval A.toLinearMap (p k) (r k)‖^2 ≤ ‖aeval A.toLinearMap q (r k)‖^2) ∧
      r (k+1) = aeval A.toLinearMap (p k) (r k)) →
    Fintype.card (Active A hA (r 0)) ≤ s → r 1 = 0

end ForsytheKrylov.NormalLowGradeContract
