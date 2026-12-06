module

public import RestartedCG.PrescribedRawPolynomialStepStatement
public import RestartedCG.QuarticExampleRawCoefficientFormula

@[expose] public section


open Polynomial ProofProject

namespace ForsytheCG

private theorem prescribedJointResidualPolynomial_eval' (q : ℝ) (w : Fin 8 → ℝ) (x : ℝ) :
    (prescribedJointResidualPolynomial q w).eval x =
      prescribedRawFactor (fun j ↦ prescribedJointCoefficient j (q,w)) x := by
  simp [prescribedJointResidualPolynomial,prescribedRawFactor,eval_finsetSum]

set_option maxHeartbeats 900000 in
theorem prescribedRawPolynomialStep : PrescribedRawPolynomialStep := by
  intro q w p lam hDet
  let c := fun j ↦ prescribedJointCoefficient j (q,w)
  have hEval (i : Fin 8) : p.eval (lam i) = prescribedJointResidualFactor i (q,w) :=
    prescribedJointResidualPolynomial_eval' q w (lam i)
  have hAt0 : p.eval 0 = 1 := by
    rw [prescribedJointResidualPolynomial_eval']
    simp [prescribedRawFactor,zero_pow (Nat.succ_ne_zero _)]
  have hDeg : p.natDegree ≤ 4 := by
    unfold p prescribedJointResidualPolynomial
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · apply natDegree_sum_le_of_forall_le
      intro j hj
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.succ_le_of_lt j.isLt)
  have hGram (j k : Fin 4) : prescribedRawGram lam w j k =
      ∑ i, w i * lam i^(j : ℕ) * lam i^((k : ℕ)+1) := by
    unfold prescribedRawGram finiteMomentGram
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_add,pow_one]
    ring
  have hRhs (j : Fin 4) : prescribedRawMomentRhs lam w j = ∑ i, w i * lam i^(j : ℕ) := by
    simp [prescribedRawMomentRhs,prescribedMoment,mul_comm]
  have hSys (j : Fin 4) : (∑ k, prescribedRawGram lam w j k * c k) = -(∑ i, w i*lam i^(j : ℕ)) := by
    have he := congrFun (prescribedJointCoefficientFormula q w hDet) j
    change (∑ k, prescribedRawGram lam w j k*c k) = -(prescribedRawMomentRhs lam w j) at he
    rwa [hRhs] at he
  refine ⟨hAt0,hDeg,hEval,?_,?_⟩
  · intro j
    calc
      _ = (∑ i, w i * lam i^(j : ℕ)) +
          ∑ i : Fin 8, ∑ k : Fin 4, w i * lam i^(j : ℕ) * lam i^((k : ℕ)+1) * c k := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [prescribedJointResidualPolynomial_eval']
        change w i * (1 + ∑ k, c k*lam i^((k : ℕ)+1)) * lam i^(j : ℕ) = _
        rw [mul_add,add_mul,mul_one,Finset.mul_sum,Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = (∑ i, w i * lam i^(j : ℕ)) + ∑ k, prescribedRawGram lam w j k*c k := by
        congr 1
        rw [Finset.sum_comm]
        simp only [hGram,Finset.sum_mul]
      _ = 0 := by rw [hSys,add_neg_cancel]
  · intro i
    simp only [hEval,prescribedJointRawRestart,prescribedJointRawNumerator,
      prescribedJointRawNormalization]

end ForsytheCG
