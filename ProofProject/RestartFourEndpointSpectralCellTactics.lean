module

public import ProofProject.RestartFourEndpointAlphaCollar
public import ProofProject.RestartFourSpectralAlphaBridge
public import ProofProject.RestartFourSpectralValueCells

@[expose] public section


/-!
# Shared tactics for tight restart-four endpoint spectral cells

The individual certificates live in small modules so that LeanCert can release
the substantial elaboration state for one group before checking the next.
-/

namespace ProofProject

noncomputable section

open Set

macro "restart_four_left_tangent_value_certificate" : tactic =>
  `(tactic| simp only [restartFourTangentBracketDiagonalSyntheticArithmetic,
      restartFourTangentBracketOffDiagonalSyntheticArithmetic,
      restartFourPReducedKernelDiagonalSyntheticArithmetic,
      restartFourQReducedKernelDiagonalSyntheticArithmetic,
      restartFourPReducedKernelOffDiagonalSyntheticArithmetic,
      restartFourQReducedKernelOffDiagonalSyntheticArithmetic,
      restartFourReducedBaseZDerivArithmetic, restartFourReducedBase,
      restartFourReducedKernel,
      restartFourDeltaSyntheticZDerivArithmetic,
      restartFourDeltaSyntheticArithmetic,
      restartFourFCoeff7, restartFourFCoeff6, restartFourFCoeff5,
      restartFourFCoeff4, restartFourFCoeff3, restartFourFCoeff2,
      restartFourFCoeff1, restartFourFCoeff0,
      restartFourQCoeff3, restartFourQCoeff2, restartFourQCoeff1,
      restartFourQCoeff0,
      restartFourPCoeff3, restartFourPCoeff2, restartFourPCoeff1,
      restartFourPCoeff0,
      restartFourQbarCoeff2, restartFourQbarCoeff1,
      restartFourQbarCoeff0,
      restartFourDirectNormalPlusArithmetic,
      restartFourDeltaPlusArithmetic,
      restartFourVCArithmetic,
      restartFourPArithmeticDeriv,
      restartFourPArithmeticValue,
      restartFourQArithmeticDeriv,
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

macro "restart_four_left_value_kernel_certificate" : tactic =>
  `(tactic| simp only [
      restartFourPReducedKernelDiagonalSyntheticArithmetic,
      restartFourQReducedKernelDiagonalSyntheticArithmetic,
      restartFourPReducedKernelOffDiagonalSyntheticArithmetic,
      restartFourQReducedKernelOffDiagonalSyntheticArithmetic,
      restartFourReducedBaseZDerivArithmetic, restartFourReducedBase,
      restartFourReducedKernel,
      restartFourDeltaSyntheticZDerivArithmetic,
      restartFourDeltaSyntheticArithmetic,
      restartFourFCoeff7, restartFourFCoeff6, restartFourFCoeff5,
      restartFourFCoeff4, restartFourFCoeff3, restartFourFCoeff2,
      restartFourFCoeff1, restartFourFCoeff0,
      restartFourQCoeff3, restartFourQCoeff2, restartFourQCoeff1,
      restartFourQCoeff0,
      restartFourPCoeff3, restartFourPCoeff2, restartFourPCoeff1,
      restartFourPCoeff0,
      restartFourQbarCoeff2, restartFourQbarCoeff1,
      restartFourQbarCoeff0,
      restartFourDeltaPlusArithmetic,
      restartFourPArithmeticDeriv,
      restartFourPArithmeticValue,
      restartFourQArithmeticDeriv,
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

macro "restart_four_left_tangent_value_from_cells_certificate" : tactic =>
  `(tactic| simp only [
      restartFourTangentBracketDiagonalFromCellsArithmetic,
      restartFourTangentBracketOffDiagonalFromCellsArithmetic,
      restartFourDeltaSyntheticArithmetic,
      restartFourFCoeff7, restartFourFCoeff6, restartFourFCoeff5,
      restartFourFCoeff4, restartFourFCoeff3, restartFourFCoeff2,
      restartFourFCoeff1, restartFourFCoeff0,
      restartFourQCoeff3, restartFourQCoeff2, restartFourQCoeff1,
      restartFourQCoeff0,
      restartFourPCoeff3, restartFourPCoeff2, restartFourPCoeff1,
      restartFourPCoeff0,
      restartFourQbarCoeff2, restartFourQbarCoeff1,
      restartFourQbarCoeff0,
      restartFourDirectNormalPlusArithmetic,
      restartFourDeltaPlusArithmetic,
      restartFourVCArithmetic,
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

macro "restart_four_left_alpha_kernel_certificate" : tactic =>
  `(tactic| simp only [
      restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic,
      restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic,
      restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic,
      restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic,
      restartFourReducedBaseZAlphaDerivArithmetic,
      restartFourReducedBaseAlphaDeriv,
      restartFourDeltaSyntheticZDerivArithmetic,
      restartFourDeltaSyntheticArithmetic,
      restartFourFCoeff7, restartFourFCoeff6, restartFourFCoeff5,
      restartFourFCoeff4, restartFourFCoeff3, restartFourFCoeff2,
      restartFourFCoeff1, restartFourFCoeff0,
      restartFourQCoeff3, restartFourQCoeff2, restartFourQCoeff1,
      restartFourQCoeff0,
      restartFourPCoeff3, restartFourPCoeff2, restartFourPCoeff1,
      restartFourPCoeff0,
      restartFourQbarCoeff2, restartFourQbarCoeff1,
      restartFourQbarCoeff0,
      restartFourDeltaPlusArithmetic,
      restartFourPArithmeticDeriv,
      restartFourPArithmeticValue,
      restartFourQArithmeticDeriv,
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

macro "restart_four_left_tangent_alpha_from_cells_certificate" : tactic =>
  `(tactic| simp only [
      restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic,
      restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic,
      restartFourDeltaRatioSyntheticAlphaDerivArithmetic,
      restartFourDirectNormalPlusAlphaDeriv,
      restartFourDirectNormalPlusArithmetic,
      restartFourDeltaSyntheticZDerivArithmetic,
      restartFourDeltaSyntheticArithmetic,
      restartFourFCoeff7, restartFourFCoeff6, restartFourFCoeff5,
      restartFourFCoeff4, restartFourFCoeff3, restartFourFCoeff2,
      restartFourFCoeff1, restartFourFCoeff0,
      restartFourQCoeff3, restartFourQCoeff2, restartFourQCoeff1,
      restartFourQCoeff0,
      restartFourPCoeff3, restartFourPCoeff2, restartFourPCoeff1,
      restartFourPCoeff0,
      restartFourQbarCoeff2, restartFourQbarCoeff1,
      restartFourQbarCoeff0,
      restartFourDeltaPlusArithmetic,
      restartFourPArithmeticDeriv,
      restartFourPArithmeticValue,
      restartFourQArithmeticDeriv,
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
