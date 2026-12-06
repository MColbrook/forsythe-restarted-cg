module

public import RestartedCG.QuarticExampleMomentOrthogonalityStatement
public import RestartedCG.QuarticExampleRawCoefficientFormula

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

theorem prescribedJointResidualMoments : PrescribedJointResidualMoments := by
  intro q w hdet p hp
  let nodes := fun i ↦ prescribedParametricNode i q
  let c := fun j ↦ prescribedJointCoefficient j (q, w)
  let r := fun i ↦ prescribedJointResidualFactor i (q, w)
  have hR (i : Fin 8) : r i = 1 + nodes i * lowerPolynomialEval c (nodes i) := by
    simp only [r, prescribedJointResidualFactor, prescribedRawFactor, lowerPolynomialEval,
      Finset.mul_sum, pow_succ, c, nodes]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h (j : Fin 4) : ∑ i, w i * r i * nodes i ^ j.val = 0 := by
    have hGr := congrFun (prescribedJointCoefficientFormula q w hdet) j
    change (finiteMomentGram 4 nodes (fun i ↦ w i * nodes i)).mulVec c j =
      -(prescribedRawMomentRhs nodes w j) at hGr
    rw [finiteMomentGram_mulVec] at hGr
    have hRhs : prescribedRawMomentRhs nodes w j = ∑ i, w i * nodes i ^ j.val := by
      simp [prescribedRawMomentRhs, prescribedMoment, mul_comm]
    rw [hRhs] at hGr
    calc
      _ = (∑ i, (w i * nodes i) * lowerPolynomialEval c (nodes i) * nodes i ^ j.val) +
          ∑ i, w i * nodes i ^ j.val := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hR]
        ring
      _ = _ := by rw [hGr, neg_add_cancel]
  have hEval (x : ℝ) : p.eval x = ∑ j : Fin 4, p.coeff j.val * x ^ j.val := by
    rw [p.eval_eq_sum_range' hp x]
    exact (Fin.sum_univ_eq_sum_range (fun j ↦ p.coeff j * x ^ j) 4).symm
  calc
    _ = ∑ i, w i * r i * ∑ j : Fin 4, p.coeff j.val * nodes i ^ j.val := by simp only [r, nodes, hEval]
    _ = ∑ j : Fin 4, p.coeff j.val * ∑ i, w i * r i * nodes i ^ j.val := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp [h]

end ForsytheCG