module

public import RestartedCG.QuarticExampleTwoRestartJetStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The signed normalized CG restart is analytic at every regular
moment-solve point of the exact prescribed spectral family. -/
def PrescribedAnalyticRawRestart : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ w : Fin 8 → ℝ,
    (prescribedJointGram (q, w)).det ≠ 0 →
    prescribedJointRawNormalization (q, w) ≠ 0 →
    AnalyticAt ℝ prescribedJointRawStep (q, w)

end ForsytheCG