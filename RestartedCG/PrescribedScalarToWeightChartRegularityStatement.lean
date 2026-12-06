module

public import RestartedCG.QuarticExampleLocalLeadingIdentityStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- Both canonical maps and the physical input normalization are regular throughout a neighborhood
of the chart at zero scale. -/
def PrescribedScalarToWeightChartRegularity : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ)
    (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    ∀ hd : IsRestartFourAlgebraicHopfCertificate d, PrescribedScalarToWeightChartRegularGerm hd

end ForsytheCG
