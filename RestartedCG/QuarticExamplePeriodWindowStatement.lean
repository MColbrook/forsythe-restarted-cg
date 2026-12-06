module

public import RestartedCG.QuarticExampleDataStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The actual parameter remains in the certified interval, the returned
frequency is positive, and its physical period satisfies the bounds in S.7. -/
def PrescribedPeriodWindow : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    ∀ μ ν : ℝ, |μ| ≤ prescribedHopfRadius → |ν| ≤ prescribedHopfRadius →
      d.qStar + μ ∈ restartFourQInterval ∧
      0 < d.omegaStar + ν ∧
      (3 : ℝ) / 2 < 2 * Real.pi / (d.omegaStar + ν) ∧
      2 * Real.pi / (d.omegaStar + ν) < 2

end ForsytheCG
