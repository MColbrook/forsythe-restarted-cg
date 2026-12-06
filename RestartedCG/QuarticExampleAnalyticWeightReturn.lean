module

public import RestartedCG.QuarticExampleAnalyticWeightReturnStatement
public import RestartedCG.PrescribedAnalyticAffineWeightChart
public import RestartedCG.QuarticExampleAnalyticRawRestart
public import RestartedCG.QuarticExampleRawChartRegularity

@[expose] public section


namespace ForsytheCG

open ProofProject

private theorem analyticRestartMultiplier (q : ℝ) (hq : q ∈ restartFourQInterval)
    (w : Fin 8 → ℝ) (hDet : (prescribedJointGram (q,w)).det ≠ 0)
    (hNorm : prescribedJointRawNormalization (q,w) ≠ 0) (i : Fin 8) :
    AnalyticAt ℝ (fun x ↦ prescribedRestartMultiplier x i) (q,w) :=
  ((prescribedJointResidualAnalyticAt q hq w hDet i).pow 2).div
    (prescribedJointNormalizationAnalyticAt q hq w hDet) hNorm

theorem prescribedAnalyticWeightReturn : PrescribedAnalyticWeightReturn := by
  intro α c v qStar omega d hd q hq z ζ E ha hbox
  let f := prescribedJointChartInv d
  let g := prescribedJointChart d
  let step := prescribedJointRawStep
  let x : ℝ × (Fin 7 → ℝ) := (q,z)
  let w := prescribedRawWeights d q (z 0) ζ E
  have hw : f x = (q,w) := rfl
  obtain ⟨_,hDet₀,hDet₁,hNorm₀,hNorm₁,_⟩ :=
    prescribedRawChartPhaseData α c v qStar omega hd q hq (z 0) ζ E ha hbox
  have hChart := prescribedAnalyticAffineWeightChart α c v qStar omega q hq
  have hf : AnalyticAt ℝ f x := hChart.1 _
  have hs₀ : AnalyticAt ℝ step (f x) := by
    rw [hw]
    exact prescribedAnalyticRawRestart q hq _ hDet₀ hNorm₀.ne'
  have hs₁ : AnalyticAt ℝ step (step (f x)) := by
    rw [hw]
    exact prescribedAnalyticRawRestart q hq _ hDet₁ hNorm₁.ne'
  have hg : AnalyticAt ℝ g (step (step (f x))) := by
    rw [hw]
    exact hChart.2 _
  let f₁ := step ∘ f
  let f₂ := step ∘ f₁
  have hf₁ : AnalyticAt ℝ f₁ x := AnalyticAt.comp (g := step) (f := f) hs₀ hf
  have hf₂ : AnalyticAt ℝ f₂ x := AnalyticAt.comp (g := step) (f := f₁) hs₁ hf₁
  refine ⟨AnalyticAt.comp (g := g) (f := f₂) hg hf₂, fun j ↦ ?_⟩
  let i := prescribedWeightExterior j
  have hm₀ : AnalyticAt ℝ (fun y ↦ prescribedRestartMultiplier y i) (f x) := by
    rw [hw]
    exact analyticRestartMultiplier q hq _ hDet₀ hNorm₀.ne' i
  have hm₁ : AnalyticAt ℝ (fun y ↦ prescribedRestartMultiplier y i) (step (f x)) := by
    rw [hw]
    exact analyticRestartMultiplier q hq _ hDet₁ hNorm₁.ne' i
  have h₀ : AnalyticAt ℝ (fun y ↦ prescribedRestartMultiplier (f y) i) x :=
    AnalyticAt.comp (g := fun y ↦ prescribedRestartMultiplier y i) (f := f) hm₀ hf
  have h₁ : AnalyticAt ℝ (fun y ↦ prescribedRestartMultiplier (f₁ y) i) x :=
    AnalyticAt.comp (g := fun y ↦ prescribedRestartMultiplier y i) (f := f₁) hm₁ hf₁
  exact h₀.mul h₁

end ForsytheCG
