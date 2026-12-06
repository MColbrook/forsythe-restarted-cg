module

public import Mathlib

@[expose] public section


open NormedSpace

namespace ForsytheCG

/-- Restrict a complex operator to the fixed real form given by
the inclusion and the real-part projection. -/
noncomputable def restrictToRealForm {E Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
    (I : E →L[ℝ] Z) (Re : Z →L[ℝ] E) (A : Z →L[ℂ] Z) : E →L[ℝ] E :=
  Re.comp ((A.restrictScalars ℝ).comp I)

/-- Real restriction preserves products, the identity and the exponential
on operators commuting with conjugation, and contracts operator norms. -/
def RealFloquetRestriction : Prop :=
  ∀ (E Z : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z],
    letI := RestrictScalars.normedSpace ℝ ℂ Z
    ∀ (I : E →L[ℝ] Z) (Re : Z →L[ℝ] E) (J : Z →L[ℝ] Z),
    let rest := restrictToRealForm I Re
    let real := fun A : Z →L[ℂ] Z ↦ ∀ z, J (A z) = A (J z)
    (∀ x, Re (I x) = x) →
    (∀ x, J (I x) = I x) →
    (∀ z, J z = z → I (Re z) = z) →
    ‖I‖ ≤ 1 → ‖Re‖ ≤ 1 →
    (∀ A, ‖rest A‖ ≤ ‖A‖) ∧ rest 1 = 1 ∧
    (∀ A, real A → ∀ x, I (rest A x) = A (I x)) ∧
    (∀ A B, real B → rest (A*B) = rest A*rest B) ∧
    (∀ A (t : ℝ), real A → rest (exp ((t : ℂ) • A)) = exp (t • rest A))

end ForsytheCG
