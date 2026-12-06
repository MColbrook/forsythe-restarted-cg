module

public import RestartedCG.PrescribedAnalyticWeightFieldStatement
public import RestartedCG.QuarticExampleAnalyticWeightReturn
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section


open ProofProject

namespace ForsytheCG

private theorem analyticOperatorApply {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : E → F →L[ℝ] G} {b : E → F} {x : E} (hA : AnalyticAt ℝ A x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (fun y ↦ A y (b y)) x := by
  let L : (F →L[ℝ] G) →L[ℝ] F →L[ℝ] G :=
    (ContinuousLinearMap.apply ℝ G : F →L[ℝ] (F →L[ℝ] G) →L[ℝ] G).flip
  exact AnalyticAt.comp (x := x) (f := fun y ↦ (A y,b y))
    (g := fun q : (F →L[ℝ] G) × F ↦ L q.1 q.2)
    (L.analyticAt_bilinear (A x,b x)) (hA.prod hb)

set_option maxHeartbeats 1800000 in
theorem prescribedAnalyticWeightField : PrescribedAnalyticWeightField := by
  intro α c v qStar omega d hd q hq z ha
  let x : PrescribedWeightChartPoint := (q,z)
  let F := prescribedConjugatedReturn d
  let b := prescribedChartBase
  have hBase : b x = (q,prescribedRawSheet (z 0)) := by
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  have hSmall : ‖(0 : Fin 4 → ℝ)‖+|(0 : Fin 2 → ℝ) 0|+|(0 : Fin 2 → ℝ) 1| ≤
      supplementDyadic (-1000000) := by
    simp only [norm_zero,Pi.zero_apply,abs_zero,add_zero]
    exact (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1000000 : ℤ)).le
  have hF : AnalyticAt ℝ F (b x) := by
    rw [hBase]
    exact (prescribedAnalyticWeightReturn α c v qStar omega hd q hq (prescribedRawSheet (z 0)) ha hSmall).1
  have hb : AnalyticAt ℝ b x := b.analyticAt x
  let A := fun y ↦ fderiv ℝ F (b y)
  let B := fun y ↦ fderiv ℝ (fderiv ℝ F) (b y)
  let V := prescribedWeightOneDirections
  let E := prescribedWeightTwoDirections
  have hA : AnalyticAt ℝ A x := AnalyticAt.comp (x := x) (f := b) hF.fderiv hb
  have hB : AnalyticAt ℝ B x := AnalyticAt.comp (x := x) (f := b) hF.fderiv.fderiv hb
  have hAV := analyticOperatorApply hA (V.analyticAt x)
  have hAE := analyticOperatorApply hA (E.analyticAt x)
  have hBV := analyticOperatorApply hB (V.analyticAt x)
  have hQ := analyticOperatorApply hBV (V.analyticAt x)
  have hM (j : Fin 2) := analyticOperatorApply hBV
    (show AnalyticAt ℝ (fun _ : PrescribedWeightChartPoint ↦ prescribedExteriorUnit j) x from analyticAt_const)
  let cCoord (i : Fin 7) := prescribedChartCoordinate i
  have hAV₀ := ((cCoord 0).analyticAt _).comp hAV
  have hVC (i : Fin 7) : AnalyticAt ℝ (fun y : PrescribedWeightChartPoint ↦ y.2 i) x :=
    (cCoord i).analyticAt x
  have hQC (i : Fin 7) := ((cCoord i).analyticAt _).comp hQ
  have hAC (i : Fin 7) := ((cCoord i).analyticAt _).comp hAE
  have hMC (j : Fin 2) := ((cCoord (prescribedChartExterior j)).analyticAt _).comp (hM j)
  have hNormal (i : Fin 7) : AnalyticAt ℝ (fun y : PrescribedWeightChartPoint ↦
      y.2 i+(B y (V y) (V y)).2 i / 2+(A y (E y)).2 i) x :=
    ((hVC i).add ((hQC i).div analyticAt_const (by norm_num))).add (hAC i)
  have hExterior (j : Fin 2) : AnalyticAt ℝ (fun y : PrescribedWeightChartPoint ↦
      y.2 (prescribedChartExterior j)*(2+(B y (V y) (prescribedExteriorUnit j)).2 (prescribedChartExterior j))) x :=
    (hVC _).mul (analyticAt_const.add (hMC j))
  change AnalyticAt ℝ (prescribedLeadingWeightField d) x
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact hAV₀
  · exact hNormal 1
  · exact hNormal 2
  · exact hNormal 3
  · exact hNormal 4
  · exact hExterior 0
  · exact hExterior 1

end ForsytheCG
