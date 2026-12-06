module

public import RestartedCG.QuarticExampleScalarHopfEigenEquationsStatement
public import RestartedCG.QuarticExampleWeightedEigenbranchStatement
public import ProofProject.RestartFourCertificateAssembly

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- A Euclidean norm bound for the normalized scalar Hopf eigenvector
after conversion of its last two components to additive masses. -/
def PrescribedActualScalarHopfNorm : Prop :=
  ∀ (hb : RestartFourCriticalAlphaBounds),
    let d := restartFourBranchSelectedData hb
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ x : PrescribedComplexState, x.ofLp 0 = 1 →
      prescribedScalarJacobian d d.qStar x = ((d.omegaStar : ℂ) * Complex.I) • x →
      ‖prescribedLogMassScale (d.amplitude d.qStar) x‖ ≤ (2 : ℝ) ^ 142

end ForsytheCG
