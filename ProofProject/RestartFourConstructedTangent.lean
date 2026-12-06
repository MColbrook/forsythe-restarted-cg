module

public import ProofProject.RestartFourTangentAlgebra

@[expose] public section


/-!
# The canonical restart-four tangent family

The construction uses only the two fixed root sheets.  Dummy values fill the
other fields of the root skeleton, avoiding any recursive dependence on the
eventual critical branch or amplitudes.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

def restartFourRootSkeleton : RestartFourAlgebraicData :=
  restartFourDataOf (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ _ ↦ 0) 0 0

def restartFourTangentVector (q a : ℝ) (g : Fin 2) : Fin 3 → ℝ :=
  restartFourConstructedTangent restartFourRootSkeleton q a g

theorem restartFourTangentVector_eq_constructed
    (alpha : ℝ → ℝ) (amplitude : ℝ → Fin 2 → ℝ)
    (qStar omegaStar q a : ℝ) (g : Fin 2) :
    restartFourTangentVector q a g =
      restartFourConstructedTangent
        (restartFourDataOf alpha amplitude restartFourTangentVector
          qStar omegaStar) q a g := by
  rfl

theorem restartFourP_eval_ne_zero_on_alpha
    {a : ℝ} (ha : a ∈ restartFourAlphaInterval) :
    restartFourP.eval a ≠ 0 := by
  classical
  rw [restartFourP, eval_prod]
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  simp only [eval_sub, eval_X, eval_C]
  apply sub_ne_zero.mpr
  fin_cases i <;>
    norm_num [restartFourPRoot, restartFourAlphaInterval] at ha ⊢ <;>
    linarith

theorem restartFourQ_eval_ne_zero_on_parameter_alpha
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) :
    (restartFourQ q).eval a ≠ 0 := by
  classical
  rw [restartFourQ, eval_mul, eval_sub, eval_X, eval_C, mul_ne_zero_iff]
  constructor
  · apply sub_ne_zero.mpr
    norm_num [restartFourQInterval, restartFourAlphaInterval] at hq ha ⊢
    linarith
  · rw [eval_prod]
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    simp only [eval_sub, eval_X, eval_C]
    apply sub_ne_zero.mpr
    fin_cases i <;>
      norm_num [restartFourQFixedRoot, restartFourAlphaInterval] at ha ⊢ <;>
      linarith

theorem restartFourDataOf_tangentConstruction
    (alpha : ℝ → ℝ) (amplitude : ℝ → Fin 2 → ℝ)
    (qStar omegaStar : ℝ) {q a : ℝ}
    (hq : q ∈ restartFourQInterval) (ha : a ∈ restartFourAlphaInterval)
    (g : Fin 2) :
    IsRestartFourTangentConstruction
      (restartFourDataOf alpha amplitude restartFourTangentVector
        qStar omegaStar) q a g := by
  exact restartFourDataOf_isTangentConstruction hq ha
    (restartFourP_eval_ne_zero_on_alpha ha)
    (restartFourQ_eval_ne_zero_on_parameter_alpha hq ha) g
    (restartFourTangentVector_eq_constructed alpha amplitude
      qStar omegaStar q a g)

end

end ProofProject
