module

public import RestartedCG.QuarticExampleLogReturnExtensionStatement
public import RestartedCG.QuarticExampleWeightedSpectralBasisStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- The derivative of the actual scalar field along the selected
equilibrium is the real matrix underlying the complex eigenbranch. -/
def PrescribedActualScalarJacobian : Prop :=
  ∀ (d : RestartFourAlgebraicData) (hd : IsRestartFourAlgebraicHopfCertificate d),
    ∀ᶠ q in 𝓝 d.qStar,
      HasFDerivAt (fun z ↦ prescribedScalarLeadingField hd (q,z))
        ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap
        (restartFourLeadingEquilibrium d q)

end ForsytheCG
