module

public import RestartedCG.PrescribedRawPolynomialStepStatement

@[expose] public section


namespace ForsytheCG

/-- The actual four-step polynomial has exact degree four and is
orthogonal against every polynomial of degree at most three. -/
def PrescribedChebyshevInput : Prop :=
  ∀ (q : ℝ) (w : Fin 8 → ℝ),
    let p := prescribedJointResidualPolynomial q w
    let lam := fun i ↦ prescribedParametricNode i q
    (prescribedJointGram (q,w)).det ≠ 0 →
    0 < prescribedJointRawNormalization (q,w) →
    p.eval 0 = 1 ∧ p.natDegree = 4 ∧
    ∀ Q : Polynomial ℝ, Q.natDegree < 4 →
      ∑ i, w i * p.eval (lam i) * Q.eval (lam i) = 0

end ForsytheCG
