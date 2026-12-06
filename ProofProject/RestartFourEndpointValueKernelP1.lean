module

public import ProofProject.RestartFourEndpointSpectralCellTactics

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourLeft_pDiagonalValue1_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    restartFourPReducedKernelDiagonalSyntheticArithmetic
        restartFourQLowerEndpoint a h0 h1 x1 ∈ Icc
      (1.9925960974970688 : ℝ)
      (1.9925960974970705 : ℝ) := by
  restart_four_left_value_kernel_certificate

end

end ProofProject
