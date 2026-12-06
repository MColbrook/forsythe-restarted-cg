module

public import RestartedCG.PrescribedConfigurationProfileSelectionStatement
public import ProofProject.RestartFourCriticalNumericalPackage
public import ProofProject.RestartFourCertificateAssembly

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The eight-dimensional CG example on the selected algebraic branch, with its prescribed
amplitude, starting index and Chebyshev lifts. -/
def CertifiedQuarticExample : Prop :=
  let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
  CertifiedCanonicalExactRestartFourConfiguration d

end ForsytheCG
