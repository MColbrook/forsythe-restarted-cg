module

public import ProofProject.RestartFourEndpointSpectralCellTactics

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourLeft_qDiagonalAlpha0_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic
        restartFourQLowerEndpoint a h0 h1 x0 ∈ Icc
      (-0.7610067201611676 : ℝ)
      (-0.7610067201611648 : ℝ) := by
  restart_four_left_alpha_kernel_certificate

end

end ProofProject
