module

public import ProofProject.RestartFourEndpointSpectralCellTactics

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourLeft_qOffDiagonalValue_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    restartFourQReducedKernelOffDiagonalSyntheticArithmetic
        restartFourQLowerEndpoint a h0 h1 x0 x1 ∈ Icc
      (6.05433052835705825 : ℝ)
      (6.05433052835705905 : ℝ) := by
  restart_four_left_value_kernel_certificate

end

end ProofProject
