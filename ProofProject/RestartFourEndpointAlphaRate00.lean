module

public import ProofProject.RestartFourEndpointSpectralCellTactics

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourLeft_tangentRateAlpha00_fromCells_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    ∀ dkp ∈ Icc (3447.38896466238 : ℝ) (3447.38896466244 : ℝ),
    ∀ dkq ∈ Icc (-0.7610067201611676 : ℝ) (-0.7610067201611648 : ℝ),
    restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic
        restartFourQLowerEndpoint a h0 h1 x0 dkp dkq ∈ Icc
      (-54080.613022166 : ℝ)
      (-54080.613022163 : ℝ) := by
  restart_four_left_tangent_alpha_from_cells_certificate

end

end ProofProject
