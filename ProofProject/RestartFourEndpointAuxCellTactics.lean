module

public import ProofProject.RestartFourEndpointSpectralCellTactics

@[expose] public section


/-!
# Shared tactics for the remaining left-endpoint spectral cells

These cells contain only the reduced normal and completion-factor arithmetic.
They are kept separate from the substantially larger tangent-kernel checks.
-/

namespace ProofProject

noncomputable section

open Set

macro "restart_four_left_aux_cell_certificate" : tactic =>
  `(tactic| simp only [
      restartFourDirectNormalPlusArithmetic,
      restartFourDirectNormalPlusAlphaDeriv,
      restartFourKappaReducedArithmetic,
      restartFourEllReducedArithmetic,
      restartFourDeltaQuotientArithmetic,
      restartFourDeltaPlusArithmetic,
      restartFourPArithmeticDeriv,
      restartFourQArithmeticDeriv,
      restartFourPArithmeticValue,
      restartFourQArithmeticValue,
      restartFourQLowerEndpoint,
      restartFourLeftCriticalAlphaLower,
      restartFourLeftCriticalAlphaUpper,
      restartFourLeftRemovedZeroLower,
      restartFourLeftRemovedZeroUpper,
      restartFourLeftRemovedOneLower,
      restartFourLeftRemovedOneUpper,
      restartFourLeftExternalZeroLower,
      restartFourLeftExternalZeroUpper,
      restartFourLeftExternalOneLower,
      restartFourLeftExternalOneUpper,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

end

end ProofProject
