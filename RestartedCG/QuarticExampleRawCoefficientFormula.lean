module

public import RestartedCG.QuarticExampleRawCoefficientFormulaStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

theorem prescribedJointGram_eq_raw (q : ℝ) (w : Fin 8 → ℝ) :
    prescribedJointGram (q, w) =
      prescribedRawGram (fun i ↦ prescribedParametricNode i q) w := by
  ext j l
  unfold prescribedJointGram prescribedJointMoment prescribedRawGram finiteMomentGram
  apply Finset.sum_congr rfl
  intro i _
  simp only [pow_add, pow_one]
  ring

theorem prescribedJointCoefficientFormula : PrescribedJointCoefficientFormula := by
  intro q w hdet
  let A := prescribedJointGram (q, w)
  let b : Fin 4 → ℝ := fun j ↦ -prescribedJointMoment j.val (q, w)
  have hb : b = -(prescribedRawMomentRhs (fun i ↦ prescribedParametricNode i q) w) := by
    ext j
    simp [b, prescribedJointMoment, prescribedRawMomentRhs, prescribedMoment, mul_comm]
  have hc : (fun j ↦ prescribedJointCoefficient j (q, w)) = (1 / A.det) • A.adjugate.mulVec b := by
    ext j
    rfl
  rw [← prescribedJointGram_eq_raw, hc, ← hb]
  change A.mulVec ((1 / A.det) • A.adjugate.mulVec b) = b
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, div_mul_cancel₀ _ hdet, one_smul]

end ForsytheCG