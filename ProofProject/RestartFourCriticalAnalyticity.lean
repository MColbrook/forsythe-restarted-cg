module

public import ProofProject.RestartFourCriticalReduction

@[expose] public section


/-!
# Analyticity of the restart-four scalar critical reduction

This module gives the exact, nonnumerical analytic closure properties needed
to select the critical value of `alpha` by an implicit-function argument.
The only domain is the specified rectangle
`restartFourQInterval ×ˢ restartFourAlphaInterval`.
-/

namespace ProofProject

noncomputable section

open Set

theorem restartFourDirectTangentVector_component_analyticOnNhd
    (g : Fin 2) (j : Fin 3) :
    AnalyticOnNhd ℝ
      (fun qa : ℝ × ℝ ↦ restartFourDirectTangentVector qa.1 qa.2 g j)
      (restartFourQInterval ×ˢ restartFourAlphaInterval) := by
  intro qa hqa
  have ht := restartFourDirectTangentVector_analyticOnNhd qa hqa
  let projg : (Fin 2 → Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) g
  have hg : AnalyticAt ℝ projg
      (restartFourDirectTangentVector qa.1 qa.2) :=
    projg.analyticAt _
  have htg := hg.comp
    (f := fun x : ℝ × ℝ ↦ restartFourDirectTangentVector x.1 x.2) ht
  have ht_g : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦ restartFourDirectTangentVector x.1 x.2 g) qa := by
    simpa [Function.comp_def, projg] using htg
  let projj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) j
  have hj : AnalyticAt ℝ projj
      (restartFourDirectTangentVector qa.1 qa.2 g) :=
    projj.analyticAt _
  have ht_gj := hj.comp
    (f := fun x : ℝ × ℝ ↦ restartFourDirectTangentVector x.1 x.2 g) ht_g
  simpa [Function.comp_def, projj] using ht_gj

theorem restartFourExternalScalar_analyticOnNhd (g : Fin 2) :
    AnalyticOnNhd ℝ
      (fun qa : ℝ × ℝ ↦ restartFourExternalScalar qa.1 g)
      (restartFourQInterval ×ˢ restartFourAlphaInterval) := by
  intro qa hqa
  exact (restartFourPlusRootBranch_analyticOnNhd
    (restartFourExternalIndex g) qa.1 hqa.1).comp analyticAt_fst

theorem restartFourDeltaExternalScalar_analyticOnNhd (g : Fin 2) :
    AnalyticOnNhd ℝ
      (fun qa : ℝ × ℝ ↦ restartFourDeltaScalar qa.1
        (restartFourExternalScalar qa.1 g))
      (restartFourQInterval ×ˢ restartFourAlphaInterval) := by
  intro qa hqa
  have hfst : AnalyticAt ℝ (fun x : ℝ × ℝ ↦ x.1) qa := analyticAt_fst
  have hx := restartFourExternalScalar_analyticOnNhd g qa hqa
  exact restartFourDeltaScalar_analyticAt_comp hx fun i ↦
    (restartFourMinusRootBranch_analyticOnNhd
      (restartFourCoreIndex i) qa.1 hqa.1).comp hfst

theorem restartFourDirectNormal_analyticOnNhd (g : Fin 2) :
    AnalyticOnNhd ℝ
      (fun qa : ℝ × ℝ ↦ restartFourDirectNormal qa.1 qa.2 g)
      (restartFourQInterval ×ˢ restartFourAlphaInterval) := by
  intro qa hqa
  have hfst : AnalyticAt ℝ (fun x : ℝ × ℝ ↦ x.1) qa := analyticAt_fst
  have hsnd : AnalyticAt ℝ (fun x : ℝ × ℝ ↦ x.2) qa := analyticAt_snd
  have hx := restartFourExternalScalar_analyticOnNhd g qa hqa
  have hpx := restartFourPScalar_analyticAt_comp hx
  have hpa := restartFourPScalar_analyticAt_comp hsnd
  have hqx := restartFourQScalar_analyticAt_comp hfst hx
  have hqaValue := restartFourQScalar_analyticAt_comp hfst hsnd
  have hxa : restartFourExternalScalar qa.1 g ≠ qa.2 :=
    restartFourExternalScalar_ne_alpha hqa.1 hqa.2 g
  have hpa0 : restartFourPScalar qa.2 ≠ 0 :=
    restartFourPScalar_ne_zero_on_alpha hqa.2
  have hqa0 : restartFourQScalar qa.1 qa.2 ≠ 0 :=
    restartFourQScalar_ne_zero_on_parameter_alpha hqa.1 hqa.2
  unfold restartFourDirectNormal
  exact (((analyticAt_const.mul hpx).div (hx.sub hsnd)
      (sub_ne_zero.mpr hxa)).mul
    ((hpx.div hpa hpa0).sub (hqx.div hqaValue hqa0)))

theorem restartFourCriticalDirection_analyticOnNhd (g : Fin 2) :
    AnalyticOnNhd ℝ
      (fun qa : ℝ × ℝ ↦ restartFourCriticalDirection qa.1 qa.2 g)
      (restartFourQInterval ×ˢ restartFourAlphaInterval) := by
  intro qa hqa
  fin_cases g
  · change AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ restartFourDirectNormal qa.1 qa.2 1) qa
    exact restartFourDirectNormal_analyticOnNhd 1 qa hqa
  · change AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ -restartFourDirectNormal qa.1 qa.2 0) qa
    exact (restartFourDirectNormal_analyticOnNhd 0 qa hqa).neg

theorem restartFourDirectTangentRate_analyticOnNhd
    (h g : Fin 2) :
    AnalyticOnNhd ℝ
      (fun qa : ℝ × ℝ ↦ restartFourDirectTangentRate qa.1 qa.2 h g)
      (restartFourQInterval ×ˢ restartFourAlphaInterval) := by
  intro qa hqa
  have hx := restartFourExternalScalar_analyticOnNhd h qa hqa
  have hdelta := restartFourDeltaExternalScalar_analyticOnNhd h qa hqa
  have ht0 := restartFourDirectTangentVector_component_analyticOnNhd g 0 qa hqa
  have ht1 := restartFourDirectTangentVector_component_analyticOnNhd g 1 qa hqa
  have ht2 := restartFourDirectTangentVector_component_analyticOnNhd g 2 qa hqa
  unfold restartFourDirectTangentRate
  exact analyticAt_const.mul
    ((hdelta.mul ((ht2.mul hx).add ht1)).add (analyticAt_const.mul ht0))

theorem restartFourCriticalDirectionalRate_analyticOnNhd (h : Fin 2) :
    AnalyticOnNhd ℝ
      (fun qa : ℝ × ℝ ↦ restartFourCriticalDirectionalRate qa.1 qa.2 h)
      (restartFourQInterval ×ˢ restartFourAlphaInterval) := by
  intro qa hqa
  unfold restartFourCriticalDirectionalRate
  apply Finset.analyticAt_fun_sum
  intro g hg
  exact (restartFourCriticalDirection_analyticOnNhd g qa hqa).mul
    (restartFourDirectTangentRate_analyticOnNhd h g qa hqa)

theorem restartFourCriticalResidual_analyticOnNhd :
    AnalyticOnNhd ℝ
      (fun qa : ℝ × ℝ ↦ restartFourCriticalResidual qa.1 qa.2)
      (restartFourQInterval ×ˢ restartFourAlphaInterval) := by
  intro qa hqa
  unfold restartFourCriticalResidual
  exact (restartFourCriticalDirectionalRate_analyticOnNhd 0 qa hqa).sub
    (restartFourCriticalDirectionalRate_analyticOnNhd 1 qa hqa)

end

end ProofProject
