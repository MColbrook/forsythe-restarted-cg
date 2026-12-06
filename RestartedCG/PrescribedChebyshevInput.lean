module

public import RestartedCG.PrescribedChebyshevInputStatement
public import RestartedCG.PrescribedRawPolynomialStep
public import RestartedCG.QuarticExampleMomentOrthogonality

@[expose] public section


namespace ForsytheCG

theorem prescribedChebyshevInput : PrescribedChebyshevInput := by
  intro q w p lam hdet hnorm
  obtain ⟨h0,hdegree,heval,_,_⟩ := prescribedRawPolynomialStep q w hdet
  have hp (i : Fin 8) : p.eval (lam i) = prescribedJointResidualFactor i (q,w) := heval i
  have hOrth (Q : Polynomial ℝ) (hQ : Q.natDegree < 4) :
      ∑ i, w i * p.eval (lam i) * Q.eval (lam i) = 0 := by
    simpa only [hp,lam] using prescribedJointResidualMoments q w hdet Q hQ
  have hEnergy : 0 < ∑ i, w i * p.eval (lam i)^2 := by
    simpa only [hp, prescribedJointRawNormalization, prescribedJointRawNumerator] using hnorm
  refine ⟨h0,le_antisymm hdegree (le_of_not_gt fun hh ↦ ?_),hOrth⟩
  have hz := hOrth p hh
  simp_rw [mul_assoc, ← pow_two] at hz
  exact hEnergy.ne' hz

end ForsytheCG
