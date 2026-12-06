module

public import RestartedCG.QuarticExampleLeadingFieldJetStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The leading field is jointly analytic throughout the recovery-root
strip on the certified parameter interval. -/
def PrescribedAnalyticWeightField : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ z : Fin 7 → ℝ,
      |z 0-α q| ≤ supplementDyadic (-24) →
      AnalyticAt ℝ (prescribedLeadingWeightField d) (q,z)

end ForsytheCG
