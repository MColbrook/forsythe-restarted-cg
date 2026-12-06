module

public import RestartedCG.QuarticExampleAffineJetsStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- Joint real analyticity of both affine charts at any parameter in the certified interval. -/
def PrescribedAnalyticAffineWeightChart : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    ∀ q ∈ restartFourQInterval,
      (∀ z, AnalyticAt ℝ (prescribedJointChartInv d) (q,z)) ∧
      (∀ w, AnalyticAt ℝ (prescribedJointChart d) (q,w))

end ForsytheCG
