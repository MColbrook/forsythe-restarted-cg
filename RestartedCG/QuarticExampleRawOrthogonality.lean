module

public import RestartedCG.QuarticExampleRawOrthogonalityStatement
public import RestartedCG.QuarticExampleRawCoefficientFormula

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open Polynomial ProofProject

theorem prescribedJointResidualFromMoments : PrescribedJointResidualFromMoments := by
  intro q w p hdet hp h0 horth
  let nodes := fun i ↦ prescribedParametricNode i q
  let c : Fin 4 → ℝ := fun j ↦ p.coeff (j.val + 1)
  let b : Fin 4 → ℝ := fun j ↦ prescribedJointCoefficient j (q, w)
  let A := prescribedRawGram nodes w
  let rhs := prescribedRawMomentRhs nodes w
  have hEq (x : ℝ) : p.eval x = prescribedRawFactor c x := by
    have hCoeff0 : p.coeff 0 = 1 := (coeff_zero_eq_eval_zero p).trans h0
    rw [p.eval_eq_sum_range' (show p.natDegree < 5 by omega) x, ← Fin.sum_univ_eq_sum_range,
      Fin.sum_univ_succ]
    simp [c, hCoeff0, prescribedRawFactor, Nat.add_comm]
  have heval (x : ℝ) : p.eval x = 1 + x * lowerPolynomialEval c x := by
    rw [hEq]
    simp only [prescribedRawFactor, lowerPolynomialEval, Finset.mul_sum, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hRhs (j : Fin 4) : rhs j = ∑ i, w i * nodes i ^ j.val := by
    simp [rhs, prescribedRawMomentRhs, prescribedMoment, mul_comm]
  have hc : A.mulVec c = -rhs := by
    ext j
    rw [Pi.neg_apply, ← add_eq_zero_iff_eq_neg, hRhs]
    change (finiteMomentGram 4 nodes (fun i ↦ w i * nodes i)).mulVec c j + _ = 0
    rw [finiteMomentGram_mulVec, ← Finset.sum_add_distrib]
    convert horth j using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [heval]
    ring
  have hb : A.mulVec b = -rhs := prescribedJointCoefficientFormula q w hdet
  have hdetA : A.det ≠ 0 := by
    simpa only [A, nodes, ← prescribedJointGram_eq_raw] using hdet
  have hcancel : b = c := by
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdetA
    have h := congrArg (fun v ↦ A⁻¹.mulVec v) (hb.trans hc.symm)
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using h
  intro x
  change prescribedRawFactor b x = p.eval x
  rw [hcancel, hEq]

end ForsytheCG