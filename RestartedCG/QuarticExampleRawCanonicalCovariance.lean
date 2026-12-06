module

public import RestartedCG.QuarticExampleRawCanonicalCovarianceStatement
public import RestartedCG.QuarticExampleLiteralFixedSheet
public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

private theorem signedRestart_eq_canonical
    (d : RestartFourAlgebraicData) (q : ℝ) (w : Fin 8 → ℝ)
    (hNodes : (fun i ↦ prescribedParametricNode i q) = fun i ↦ restartFourSelectedSpectrum d q i + 5)
    (hReg : PrescribedRawCanonicalRegular d q w) :
    prescribedJointRawRestart (q, w) = generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q) w := by
  let nodes := restartFourSelectedSpectrum d q
  let p := canonicalMonicPolynomial 4 nodes w
  let s : ℝ := (p.eval (-5))⁻¹
  let h := canonicalMonicEnergy 4 nodes w
  have hp : IsMonicOfDegree p 4 :=
    generalMonicPolynomial_isMonicOfDegree (by decide) (generalMonicCoefficients 4 nodes w)
  have hp0 : p.eval (-5) ≠ 0 := hReg.shiftedEval
  have hRes := prescribedShiftedCanonicalResidual q w nodes p hNodes hp hReg.centeredGram
    hReg.shiftedGram hReg.rawGram rfl hp0
  have hNormal : prescribedJointRawNormalization (q, w) = s ^ 2 * h := by
    unfold prescribedJointRawNormalization prescribedJointRawNumerator h canonicalMonicEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hRes i]
    change w i * (s * _) ^ 2 = _
    ring
  rw [generalSquaredWeightMap_eq_generalMonicSquaredWeightMap _ _ _ hReg.centeredEval]
  funext i
  simp only [prescribedJointRawRestart, prescribedJointRawNumerator, hNormal, hRes,
    generalMonicSquaredWeightMap]
  change w i * (s * p.eval (nodes i)) ^ 2 / (s ^ 2 * h) =
    w i * p.eval (nodes i) ^ 2 / h
  have hs : s ≠ 0 := inv_ne_zero hp0
  by_cases hh : h = 0
  · simp [hh]
  · field_simp [hs, hh]
    <;> ring

theorem prescribedRawCanonicalCovariance : PrescribedRawCanonicalCovariance := by
  intro α c v qStar omega q w d w' hP hQ
  have hNodes : (fun i ↦ prescribedParametricNode i q) = fun i ↦ restartFourSelectedSpectrum d q i + 5 := by
    funext i
    fin_cases i <;> rfl
  have hstep : prescribedJointRawStep (q, w) = (q, w') :=
    Prod.ext rfl (signedRestart_eq_canonical d q w hNodes hP)
  have hreturn : prescribedJointRawStep (q, w') =
      (q, restartFourSelectedSquaredWeightReturn d q w) :=
    Prod.ext rfl (signedRestart_eq_canonical d q w' hNodes hQ)
  unfold prescribedJointRawReturn
  rw [hstep, hreturn]

end ForsytheCG
