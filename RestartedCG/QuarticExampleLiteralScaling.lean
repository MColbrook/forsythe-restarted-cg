module

public import RestartedCG.QuarticExampleLiteralScalingStatement
public import RestartedCG.QuarticExampleRawAffineChart
public import RestartedCG.QuarticExampleLiteralFixedSheet
public import RestartedCG.QuarticExampleRawFactors
public import RestartedCG.QuarticExampleSpectralDerivatives
public import ProofProject.RestartFourFixedSheetDynamics

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

private theorem restartExteriorMultiplier (x : ℝ × (Fin 8 → ℝ)) (i : Fin 8) :
    prescribedJointRawRestart x i = x.2 i * prescribedRestartMultiplier x i := by
  unfold prescribedJointRawRestart prescribedJointRawNumerator prescribedRestartMultiplier
  rw [mul_div_assoc]

theorem prescribedLiteralScaling : PrescribedLiteralScaling := by
  intro d t q z g
  have h (y : Fin 7 → ℝ) :
      (prescribedConjugatedReturn d (q, y)).2 (prescribedChartExterior g) =
        y (prescribedChartExterior g) * prescribedReturnMultiplier d (q, y) g := by
    let x := prescribedJointChartInv d (q, y)
    let i := prescribedWeightExterior g
    have hproj (w : Fin 8 → ℝ) : prescribedRawChart d q w (prescribedChartExterior g) = w i := by
      fin_cases g <;> rfl
    have hweight : x.2 i = y (prescribedChartExterior g) := by fin_cases g <;> rfl
    change prescribedRawChart d q (prescribedJointRawRestart (prescribedJointRawStep x))
      (prescribedChartExterior g) = _
    rw [hproj, restartExteriorMultiplier]
    change prescribedJointRawRestart x i * prescribedRestartMultiplier (prescribedJointRawStep x) i = _
    rw [restartExteriorMultiplier, hweight]
    simp only [prescribedReturnMultiplier, x, i, mul_assoc]
  refine ⟨h z, fun ht ↦ ?_⟩
  let y := prescribedWeightScale t z
  have hScale : y (prescribedChartExterior g) = t ^ 2 * z (prescribedChartExterior g) := by
    fin_cases g <;> rfl
  have hUnscale (u : Fin 7 → ℝ) :
      prescribedWeightUnscale t u (prescribedChartExterior g) =
        (1 + t) ^ 2 * u (prescribedChartExterior g) / t ^ 2 := by fin_cases g <;> rfl
  unfold prescribedWeightRescaledReturn
  rw [hUnscale, h y, hScale]
  field_simp [ht] <;> ring

private theorem monicMultiplierAtFixed (q : ℝ) (w centered : Fin 8 → ℝ)
    (p : Polynomial ℝ) (hp : p.eval (-5) ≠ 0)
    (hres : ∀ i, prescribedJointResidualFactor i (q, w) = (p.eval (-5))⁻¹ * p.eval (centered i))
    (hEnergy : ∑ i, w i * p.eval (centered i) ^ 2 = restartFourC) (i : Fin 8) :
    prescribedRestartMultiplier (q, w) i = p.eval (centered i) ^ 2 / restartFourC := by
  let c := (p.eval (-5))⁻¹
  have hc : c ≠ 0 := inv_ne_zero hp
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hn : prescribedJointRawNormalization (q, w) = c ^ 2 * restartFourC := by
    rw [← hEnergy, Finset.mul_sum]
    unfold prescribedJointRawNormalization prescribedJointRawNumerator
    apply Finset.sum_congr rfl
    intro j _
    rw [hres j]
    change w j * (c * _) ^ 2 = _
    ring
  unfold prescribedRestartMultiplier
  rw [hn, hres i]
  change (c * _) ^ 2 / (c ^ 2 * restartFourC) = _
  field_simp [hc, hC] <;> ring

set_option maxHeartbeats 1000000 in
theorem prescribedLiteralSheetNeutrality : PrescribedLiteralSheetNeutrality := by
  intro α c v qStar omega d hd q hq a ha
  let wP := restartFourEmbeddedWeightP d q a
  let wQ := restartFourEmbeddedWeightQ d q a
  let z := prescribedRawSheet a
  let centered := restartFourSelectedSpectrum d q
  have hInv : prescribedJointChartInv d (q, z) = (q, wP) := by
    have hh : prescribedRawChartInv d q z = wP := by
      funext i
      fin_cases i <;> simp [prescribedRawChartInv, prescribedRawWeights, z, wP, prescribedRawSheet,
        restartFourEmbeddedWeightP]
    exact Prod.ext rfl hh
  obtain ⟨hP, hQ, hstepP, hstepQ⟩ := prescribedLiteralFixedSheet α c v qStar omega hd q hq a ha
  have hstep : prescribedJointRawStep (q, wP) = (q, wQ) := Prod.ext rfl hstepP
  have hstep' : prescribedJointRawStep (q, wQ) = (q, wP) := Prod.ext rfl hstepQ
  refine ⟨?_, ?_⟩
  · unfold prescribedConjugatedReturn Function.comp
    rw [hInv]
    unfold prescribedJointRawReturn
    rw [hstep, hstep', ← hInv]
    change (q, prescribedRawChart d q (prescribedRawChartInv d q z)) = (q, z)
    exact Prod.ext rfl ((prescribedRawAffineChart α c v qStar omega q hq).2.2.1 z)
  · intro g
    let i := prescribedWeightExterior g
    have hi : centered i = restartFourPlusRootBranch q (restartFourExternalIndex g) := by
      fin_cases g <;> rfl
    have hExt := restartFourFplus_eval_plusRootBranch hq (restartFourExternalIndex g)
    rw [← hi] at hExt
    have hnode : prescribedParametricNode i q = centered i + 5 := by fin_cases g <;> rfl
    have hh := (prescribedSpectralDerivativeBounds q hq i).1
    rw [hnode] at hh
    have hRange : centered i ∈ Set.Icc (-5 : ℝ) 5 :=
      ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
    have hN := prescribedFixedPhaseFactors q hq (centered i) hRange (Or.inr hExt)
    have hfactor := restartFourDataOf_Fminus_eq_H_mul_Delta α c v qStar omega hq
    have hc := (restartFourDataOf_coreRoot_strictMono α c v qStar omega hq).injective
    have mP := monicMultiplierAtFixed q wP centered restartFourP hN.1 hP
      (restartFourEmbeddedWeightP_monicEnergy_eq_C hfactor hc) i
    have mQ := monicMultiplierAtFixed q wQ centered (restartFourQ q) hN.2.1 hQ
      (restartFourEmbeddedWeightQ_monicEnergy_eq_C hfactor hc) i
    have hPQ : restartFourP.eval (centered i) * (restartFourQ q).eval (centered i) = -restartFourC := by
      simp only [restartFourFplus, eval_add, eval_mul, eval_C] at hExt
      linarith only [hExt]
    unfold prescribedReturnMultiplier
    rw [hInv]
    change prescribedRestartMultiplier (q, wP) i *
      prescribedRestartMultiplier (prescribedJointRawStep (q, wP)) i = 1
    rw [hstep, mP, mQ]
    have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
    rw [← mul_div_mul_comm, ← mul_pow, hPQ, neg_sq, ← pow_two]
    exact div_self (pow_ne_zero 2 hC)

end ForsytheCG