module

public import RestartedCG.QuarticExampleCoreReturnRatioStatement
public import RestartedCG.QuarticExampleAnalyticRawRestart

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

private theorem coreNodeAnalytic (q : ℝ) (hq : q ∈ restartFourQInterval) (w : Fin 8 → ℝ) (i : Fin 6) :
    AnalyticAt ℝ (fun x : ℝ × (Fin 8 → ℝ) ↦ prescribedCoreNodes x.1 i) (q, w) :=
  (prescribedSpectralDerivativeBounds q hq (rawCoreIndex i)).2.1.comp analyticAt_fst

private theorem coreBarycentricAnalytic (q : ℝ) (hq : q ∈ restartFourQInterval)
    (w : Fin 8 → ℝ) (i : Fin 6) :
    AnalyticAt ℝ (fun x : ℝ × (Fin 8 → ℝ) ↦
      prescribedCoreNodalDerivative (prescribedCoreNodes x.1) i) (q, w) := by
  have he : (fun x : ℝ × (Fin 8 → ℝ) ↦ prescribedCoreNodalDerivative (prescribedCoreNodes x.1) i) =
      fun x ↦ ∏ j ∈ Finset.univ.erase i, (prescribedCoreNodes x.1 i - prescribedCoreNodes x.1 j) := by
    funext x
    unfold prescribedCoreNodalDerivative Lagrange.nodal
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j : Fin 6 ↦ X - C (prescribedCoreNodes x.1 j)) (Finset.mem_univ i)]
    simp [derivative_mul, eval_prod]
  rw [he]
  apply Finset.analyticAt_fun_prod
  intro j _
  exact (coreNodeAnalytic q hq w i).sub (coreNodeAnalytic q hq w j)

private theorem coreResidueAnalytic (q : ℝ) (hq : q ∈ restartFourQInterval)
    (w : Fin 8 → ℝ) (hd : (prescribedJointGram (q, w)).det ≠ 0) (i : Fin 6) :
    AnalyticAt ℝ (fun x : ℝ × (Fin 8 → ℝ) ↦ prescribedCoreResidues x i) (q, w) := by
  let L : (Fin 8 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (rawCoreIndex i)
  have hL : AnalyticAt ℝ (fun x : ℝ × (Fin 8 → ℝ) ↦ x.2 (rawCoreIndex i)) (q, w) :=
    (L.analyticAt _).comp analyticAt_snd
  exact hL.mul (prescribedJointResidualAnalyticAt q hq w hd (rawCoreIndex i))

theorem prescribedCoreResidueSlopeAnalyticAt (q : ℝ) (hq : q ∈ restartFourQInterval)
    (w : Fin 8 → ℝ) (hd : (prescribedJointGram (q, w)).det ≠ 0)
    (hn : Function.Injective (prescribedCoreNodes q)) :
    AnalyticAt ℝ prescribedCoreResidueSlope (q, w) := by
  let n := prescribedCoreNodes
  let d := prescribedCoreNodalDerivative
  have h (i : Fin 6) := (coreResidueAnalytic q hq w hd i).mul (coreBarycentricAnalytic q hq w i)
  unfold prescribedCoreResidueSlope prescribedResidueSlope
  refine ((h 1).sub (h 0)).div
    ((coreNodeAnalytic q hq w 1).sub (coreNodeAnalytic q hq w 0)) ?_
  exact sub_ne_zero.mpr (fun he ↦ (by decide : (1 : Fin 6) ≠ 0) (hn he))

theorem prescribedCoreRecoveryRootAnalyticAt (q : ℝ) (hq : q ∈ restartFourQInterval)
    (w : Fin 8 → ℝ) (hd : (prescribedJointGram (q, w)).det ≠ 0)
    (hn : Function.Injective (prescribedCoreNodes q))
    (hs : prescribedCoreResidueSlope (q, w) ≠ 0) :
    AnalyticAt ℝ prescribedCoreRecoveryRoot (q, w) := by
  have hm := prescribedCoreResidueSlopeAnalyticAt q hq w hd hn
  have hR := (coreResidueAnalytic q hq w hd 0).mul (coreBarycentricAnalytic q hq w 0)
  unfold prescribedCoreRecoveryRoot prescribedResidueIntercept
  exact (hR.sub (hm.mul (coreNodeAnalytic q hq w 0))).neg.div hm hs

theorem prescribedCoreReturnRatioScaleAnalyticAt (q : ℝ) (hq : q ∈ restartFourQInterval)
    (w : Fin 8 → ℝ) (hd : (prescribedJointGram (q, w)).det ≠ 0)
    (hZ : prescribedJointRawNormalization (q, w) ≠ 0)
    (hn : Function.Injective (prescribedCoreNodes q))
    (hs : prescribedCoreResidueSlope (q, w) ≠ 0)
    (hd' : (prescribedJointGram (prescribedJointRawStep (q, w))).det ≠ 0)
    (hZ' : prescribedJointRawNormalization (prescribedJointRawStep (q, w)) ≠ 0) :
    AnalyticAt ℝ prescribedCoreReturnRatioScale (q, w) := by
  let y := prescribedJointRawStep (q, w)
  have hstep := prescribedAnalyticRawRestart q hq w hd hZ
  have hM := prescribedCoreResidueSlopeAnalyticAt q hq w hd hn
  have hMy : AnalyticAt ℝ prescribedCoreResidueSlope y :=
    prescribedCoreResidueSlopeAnalyticAt q hq y.2 hd' hn
  have hM' : AnalyticAt ℝ (fun x ↦ prescribedCoreResidueSlope (prescribedJointRawStep x)) (q, w) :=
    AnalyticAt.comp (g := prescribedCoreResidueSlope) (f := prescribedJointRawStep) hMy hstep
  have hN := prescribedJointNormalizationAnalyticAt q hq w hd
  have hNy : AnalyticAt ℝ prescribedJointRawNormalization y :=
    prescribedJointNormalizationAnalyticAt q hq y.2 hd'
  have hN' : AnalyticAt ℝ (fun x ↦ prescribedJointRawNormalization (prescribedJointRawStep x)) (q, w) :=
    AnalyticAt.comp (g := prescribedJointRawNormalization) (f := prescribedJointRawStep) hNy hstep
  exact (((hN.mul hM').div hM hs).pow 2).div (hN.mul hN') (mul_ne_zero hZ hZ')

end ForsytheCG