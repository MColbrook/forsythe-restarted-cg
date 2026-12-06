module

public import ProofProject.RestartFourEndpointAuxCellTactics

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourLeft_normal0_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    restartFourDirectNormalPlusArithmetic restartFourQLowerEndpoint a x0 ∈ Icc
      (-664.6572048908460 : ℝ) (-664.6572048908457 : ℝ) := by
  restart_four_left_aux_cell_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourLeft_normal1_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    restartFourDirectNormalPlusArithmetic restartFourQLowerEndpoint a x1 ∈ Icc
      (0.0770325095801181 : ℝ) (0.0770325095801184 : ℝ) := by
  restart_four_left_aux_cell_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourLeft_normalAlpha0_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ x0 ∈ Icc restartFourLeftExternalZeroLower restartFourLeftExternalZeroUpper,
    restartFourDirectNormalPlusAlphaDeriv restartFourQLowerEndpoint a x0 ∈ Icc
      (559.9357547912670 : ℝ) (559.9357547912680 : ℝ) := by
  restart_four_left_aux_cell_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourLeft_normalAlpha1_raw :
    ∀ a ∈ Icc restartFourLeftCriticalAlphaLower restartFourLeftCriticalAlphaUpper,
    ∀ x1 ∈ Icc restartFourLeftExternalOneLower restartFourLeftExternalOneUpper,
    restartFourDirectNormalPlusAlphaDeriv restartFourQLowerEndpoint a x1 ∈ Icc
      (0.1982059566926241 : ℝ) (0.1982059566926245 : ℝ) := by
  restart_four_left_aux_cell_certificate

end

end ProofProject
