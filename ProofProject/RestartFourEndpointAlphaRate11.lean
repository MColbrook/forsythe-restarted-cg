module

public import ProofProject.RestartFourEndpointSpectralCellTactics

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourLeft_tangentRateAlpha11_fromCells_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    ∀ dkp ∈ Icc (1.05159757109728 : ℝ) (1.05159757109733 : ℝ),
    ∀ dkq ∈ Icc (-1591.0059377031268060 : ℝ) (-1591.0059377029501840 : ℝ),
    restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic
        restartFourQLowerEndpoint a h0 h1 x1 dkp dkq ∈ Icc
      (2.04989805702 : ℝ)
      (2.04989805704 : ℝ) := by
  restart_four_left_tangent_alpha_from_cells_certificate

end

end ProofProject
