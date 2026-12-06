module

public import RestartedCG.QuarticExamplePositivityStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The Q-phase lower weight margin throughout the whole signed raw-chart
recovery-root interval, as needed for the second restart. -/
def PrescribedSecondCoreWeightMargin : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ a : ℝ,
      |a - d.alpha q| ≤ supplementDyadic (-24) →
      ∀ i, supplementDyadic (-20) < restartFourWeightQ d q a i

end ForsytheCG