module

public import ProofProject.SixNodeFactorUpdate
public import ProofProject.ThreeStepWeightMap

@[expose] public section


/-!
# Critical-point facts forced by a six-node common factor

At a fixed factorization `P*Q = D + C`, every common root of the two
cubics is an off-node critical point of the nodal sextic, at the common
critical level `-C`. These are the elementary algebraic inputs preceding
the tied-Morse normal form in the ideal-membership criterion.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- A common root on a fixed six-node sheet is an off-node critical point
of the nodal polynomial, and its nodal value is the negative energy. -/
theorem sixNode_commonRoot_fixedSheet_critical_offNode
    {lam base : Fin 6 → ℝ} {P Q : Polynomial ℝ} {x : ℝ}
    (hfixed : P * Q = sixNodeNodalPolynomial lam +
      Polynomial.C (threeStepWeightEnergy lam base))
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hPx : P.eval x = 0) (hQx : Q.eval x = 0) :
    (sixNodeNodalPolynomial lam).eval x =
        -threeStepWeightEnergy lam base ∧
      (Polynomial.derivative (sixNodeNodalPolynomial lam)).eval x = 0 ∧
      ∀ i : Fin 6, x ≠ lam i := by
  have heval := congrArg (fun R : Polynomial ℝ ↦ R.eval x) hfixed
  have hlevel : (sixNodeNodalPolynomial lam).eval x =
      -threeStepWeightEnergy lam base := by
    simp only [Polynomial.eval_mul, hPx, hQx, zero_mul,
      Polynomial.eval_add, Polynomial.eval_C] at heval
    linarith
  have hderiv := congrArg Polynomial.derivative hfixed
  have hderivEval := congrArg (fun R : Polynomial ℝ ↦ R.eval x) hderiv
  have hcritical :
      (Polynomial.derivative (sixNodeNodalPolynomial lam)).eval x = 0 := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_C, add_zero, Polynomial.eval_add,
      Polynomial.eval_mul, hPx, hQx, mul_zero, zero_mul, add_zero] at hderivEval
    exact hderivEval.symm
  refine ⟨hlevel, hcritical, ?_⟩
  intro i hxi
  subst x
  rw [sixNodeNodalPolynomial_eval_node] at hlevel
  exact henergy (neg_eq_zero.mp hlevel.symm)

/-- Hence any two common roots have the same nodal critical value. -/
theorem sixNode_nodalPolynomial_eval_eq_of_commonRoots_fixedSheet
    {lam base : Fin 6 → ℝ} {P Q : Polynomial ℝ} {x y : ℝ}
    (hfixed : P * Q = sixNodeNodalPolynomial lam +
      Polynomial.C (threeStepWeightEnergy lam base))
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hPx : P.eval x = 0) (hQx : Q.eval x = 0)
    (hPy : P.eval y = 0) (hQy : Q.eval y = 0) :
    (sixNodeNodalPolynomial lam).eval x =
      (sixNodeNodalPolynomial lam).eval y := by
  rw [(sixNode_commonRoot_fixedSheet_critical_offNode
      hfixed henergy hPx hQx).1,
    (sixNode_commonRoot_fixedSheet_critical_offNode
      hfixed henergy hPy hQy).1]

end

end ProofProject
