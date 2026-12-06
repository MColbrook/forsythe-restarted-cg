module

public import ProofProject.RestartFourEndpointSpectralCellTactics

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourLeft_tangentRate00_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    (-2 / restartFourC) *
        restartFourTangentBracketDiagonalSyntheticArithmetic
          restartFourQLowerEndpoint a h0 h1 x0 ∈ Icc
      (-202764.0688260586834773 : ℝ)
      (-202764.0688260585574919 : ℝ) := by
  restart_four_left_tangent_value_certificate

end

end ProofProject
