module

public import ProofProject.RestartFourEndpointAuxCellTactics

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourLeft_kappa_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ h0 ∈ Icc restartFourLeftRemovedZeroLower restartFourLeftRemovedZeroUpper,
    ∀ h1 ∈ Icc restartFourLeftRemovedOneLower restartFourLeftRemovedOneUpper,
    restartFourKappaReducedArithmetic restartFourQLowerEndpoint a h0 h1 ∈ Icc
      (-125.353057746707 : ℝ) (-125.353057746706 : ℝ) := by
  restart_four_left_aux_cell_certificate

end

end ProofProject
