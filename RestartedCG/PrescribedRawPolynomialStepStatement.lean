module

public import RestartedCG.QuarticExampleRawCoefficientFormulaStatement
public import RestartedCG.QuarticExampleRawRestartJetStatement

@[expose] public section


open Polynomial

namespace ForsytheCG

/-- The normalized quartic used by the signed raw restart. -/
noncomputable def prescribedJointResidualPolynomial (q : ℝ) (w : Fin 8 → ℝ) : Polynomial ℝ :=
  1 + ∑ j : Fin 4, Polynomial.C (prescribedJointCoefficient j (q,w))*Polynomial.X^((j : ℕ)+1)

/-- The actual signed map is a polynomial restart with the Galerkin
moments and the unit normalization of (S.2.3). -/
def PrescribedRawPolynomialStep : Prop :=
  ∀ (q : ℝ) (w : Fin 8 → ℝ),
    let p := prescribedJointResidualPolynomial q w
    let lam := fun i ↦ prescribedParametricNode i q
    (prescribedJointGram (q,w)).det ≠ 0 →
    p.eval 0 = 1 ∧ p.natDegree ≤ 4 ∧
    (∀ i, p.eval (lam i) = prescribedJointResidualFactor i (q,w)) ∧
    (∀ j : Fin 4, ∑ i, w i * p.eval (lam i) * lam i^(j : ℕ) = 0) ∧
    (∀ i, prescribedJointRawRestart (q,w) i =
      w i*p.eval (lam i)^2/(∑ j, w j*p.eval (lam j)^2))

end ForsytheCG
