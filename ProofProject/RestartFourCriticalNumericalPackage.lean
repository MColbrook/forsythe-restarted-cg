module

public import ProofProject.RestartFourCriticalAlphaDerivativeCertificate
public import ProofProject.RestartFourCertificateAssembly

@[expose] public section


/-!
# Certified restart-four critical numerical package

This module exposes the six reduced kernel-checked inequalities through the
two structure interfaces consumed by the restart-four certificate assembly.
-/

namespace ProofProject

noncomputable section

theorem restartFourCriticalAlphaBounds_certified :
    RestartFourCriticalAlphaBounds where
  lowerFace := restartFourCritical_residualLower_certified
  upperFace := restartFourCritical_residualUpper_certified
  alphaDeriv := restartFourCritical_alphaDeriv_certified

theorem restartFourCriticalPositivityBounds_certified :
    RestartFourCriticalPositivityBounds where
  normalZeroNeg := restartFourCritical_normalZeroNeg_certified
  normalOnePos := restartFourCritical_normalOnePos_certified
  rateZeroPos := restartFourCritical_rateZero_certified

end

end ProofProject
