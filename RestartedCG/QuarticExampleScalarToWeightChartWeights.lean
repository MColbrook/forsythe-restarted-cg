module

public import RestartedCG.QuarticExampleScalarToWeightChartWeightsStatement
public import RestartedCG.PrescribedAnalyticAffineWeightChart

@[expose] public section


namespace ForsytheCG

open ProofProject

theorem prescribedScalarToWeightChartWeightsAnalytic : PrescribedScalarToWeightChartWeights := by
  intro α c v qStar omega d hd x₀
  let p : PrescribedScalarTimePoint := (x₀,0)
  let Y := restartFourCurrentRescaledPhysicalPoint d
  let W := fun y : ℝ × (Fin 7 → ℝ) ↦ restartFourCurrentIntrinsicScalarChartToWeight hd y.1 y.2
  have hY : AnalyticAt ℝ Y p := restartFourCurrentRescaledPhysicalPoint_analyticAt hd
  have hY₀ : Y p = x₀ := restartFourCurrentRescaledPhysicalPoint_base d
  have hW : AnalyticAt ℝ W x₀ := restartFourCurrentIntrinsicScalarChartToWeight_joint_analyticAt hd
  have hRaw : AnalyticAt ℝ (prescribedScalarToWeightChartWeights hd) p :=
    (analyticAt_fst.comp hY).prod (hW.comp_of_eq hY hY₀)
  have he : prescribedScalarToWeightChartWeights hd p =
      (d.qStar, restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar)) := by
    unfold prescribedScalarToWeightChartWeights
    change ((Y p).1, W (Y p)) = _
    rw [hY₀]
    exact Prod.ext rfl (restartFourCurrentIntrinsicScalarChartToWeight_base hd)
  have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hDecoder := (prescribedAnalyticAffineWeightChart α c v qStar omega d.qStar hq).2
    (restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar))
  have hg : AnalyticAt ℝ (prescribedUnscaledAffineWeightChart hd) p :=
    analyticAt_snd.comp ((hDecoder.comp_of_eq hRaw he))
  have hDis (q : ℝ) (z : Fin 7 → ℝ) (n : ℕ) (hn : 1 ≤ n) :
      prescribedScalarToWeightChartWeights hd ((q,z),(n : ℝ)⁻¹) =
        (q,restartFourCurrentIntrinsicLogChartToWeight hd q (restartFourLogChartScale d q n z)) := by
    unfold prescribedScalarToWeightChartWeights
    rw [restartFourCurrentRescaledPhysicalPoint_discrete d q hn z]
    rfl
  refine ⟨hRaw,hg,hDis,fun q z n hn ↦ ?_⟩
  unfold prescribedUnscaledAffineWeightChart prescribedLogToScaledWeight
  rw [hDis q z n hn]
  rfl

end ForsytheCG
