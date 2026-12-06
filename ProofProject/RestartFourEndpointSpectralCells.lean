module

public import ProofProject.RestartFourEndpointTangentValuesZero
public import ProofProject.RestartFourEndpointTangentValuesOne
public import ProofProject.RestartFourEndpointAlphaKernelsZero
public import ProofProject.RestartFourEndpointAlphaKernelsOffDiagonal
public import ProofProject.RestartFourEndpointAlphaKernelsOne
public import ProofProject.RestartFourEndpointAlphaRatesZero
public import ProofProject.RestartFourEndpointAlphaRatesOne

@[expose] public section


/-!
# Tight spectral cells at the left restart-four endpoint

This facade collects the small independently kernel-checked endpoint
certificates. Keeping the numerical leaves in separate modules avoids
retaining every LeanCert elaboration graph in one process.
-/

namespace ProofProject

end ProofProject
