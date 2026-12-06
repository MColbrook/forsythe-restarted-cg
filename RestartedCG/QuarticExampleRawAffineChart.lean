module

public import RestartedCG.QuarticExampleRawAffineChartStatement
public import RestartedCG.QuarticExampleChartSlope
public import ProofProject.RestartFourAffineFixedPoint

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

theorem prescribedRawAffineChart : PrescribedRawAffineChart := by
  intro α c v qStar ω d q hq
  have hcore := (restartFourDataOf_coreRoot_strictMono α c v qStar ω hq).injective
  have hfactor := restartFourDataOf_Fminus_eq_H_mul_Delta α c v qStar ω hq
  have hQ := restartFourQ_eval_coreRoot_ne_zero hfactor (0 : Fin 6)
  have hΔ := restartFourDelta_derivative_coreRoot_ne_zero hcore (0 : Fin 6)
  let ξ := restartFourCoreRoot d q 0
  let P := (restartFourQ q).eval ξ
  let D := (restartFourDelta d q).derivative.eval ξ
  have hQ' : P ≠ 0 := hQ
  have hΔ' : D ≠ 0 := hΔ
  have hderiv (a : ℝ) :
      HasDerivAt (fun x ↦ restartFourWeightP d q x 0) (prescribedChartSlopeValue d q) a := by
    have h := (((hasDerivAt_const a ξ).sub (hasDerivAt_id a)).mul_const P).div_const D
    change HasDerivAt (fun x ↦ (ξ - x) * P / D) (-P / D) a
    simpa [id] using h
  obtain ⟨s, hs, h⟩ := prescribedRawChartSlope α c v qStar ω q hq
  have hSlope : s = prescribedChartSlopeValue d q := (h 0).unique (hderiv 0)
  rw [hSlope] at hs
  have hrec (w : Fin 8 → ℝ) :
      (w 0 - restartFourWeightP d q 0 0) / prescribedChartSlopeValue d q =
        restartFourAffineChartRecovery d q w := by
    change (w 0 - (ξ - 0) * P / D) / (-P / D) = ξ - w 0 * D / P
    field_simp [hQ', hΔ']
    ring
  have hw (w : Fin 8 → ℝ) :
      prescribedRawChart d q w = restartFourAffineWeightToChart d q 0 w := by
    unfold prescribedRawChart
    rw [hrec w]
    funext i
    fin_cases i <;> simp [restartFourAffineWeightToChart]
  have hz (z : Fin 7 → ℝ) :
      prescribedRawChartInv d q z = restartFourAffineChartToWeight d q 0 z := by
    funext i
    fin_cases i <;> simp [prescribedRawChartInv, prescribedRawWeights, restartFourAffineChartToWeight]
  have hsum (a : ℝ) : ∑ i, restartFourWeightP d q a i = 1 :=
    restartFourWeightP_sum_eq_one hcore
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro z
    rw [hz z]
    exact restartFourAffineChartToWeight_sum hsum z
  · intro z
    rw [hz z, hw]
    exact restartFourAffineWeightToChart_toWeight hQ hΔ z
  · intro w hw'
    rw [hw w, hz]
    exact restartFourAffineChartToWeight_weightToChart hQ hΔ hsum hw'

end ForsytheCG