module

public import ProofProject.RestartFourEndpointSpectralCellTactics

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem restartFourLeft_tangentRateAlpha10_fromCells_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    ∀ dkp ∈ Icc (3.15502541036248 : ℝ) (3.15502541036252 : ℝ),
    ∀ dkq ∈ Icc (-2.5772891624930399 : ℝ) (-2.5772891624930362 : ℝ),
    restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic
        restartFourQLowerEndpoint a h0 h1 x0 x1 dkp dkq ∈ Icc
      (311467.69820622 : ℝ)
      (311467.69820624 : ℝ) := by
  restart_four_left_tangent_alpha_from_cells_certificate

end

end ProofProject
