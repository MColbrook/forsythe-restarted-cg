module

public import ProofProject.RestartFourEndpointSpectralCellTactics

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourLeft_pDiagonalAlpha1_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic
        restartFourQLowerEndpoint a h0 h1 x1 ∈ Icc
      (1.05159757109728 : ℝ)
      (1.05159757109733 : ℝ) := by
  restart_four_left_alpha_kernel_certificate

end

end ProofProject
