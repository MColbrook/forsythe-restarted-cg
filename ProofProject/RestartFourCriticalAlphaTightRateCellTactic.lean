module

public import ProofProject.RestartFourCriticalAlphaTightKernelP0
public import ProofProject.RestartFourCriticalAlphaTightKernelQ0
public import ProofProject.RestartFourCriticalAlphaTightKernelPOff
public import ProofProject.RestartFourCriticalAlphaTightKernelQOff
public import ProofProject.RestartFourCriticalAlphaTightKernelP1
public import ProofProject.RestartFourCriticalAlphaTightKernelQ1
public import ProofProject.RestartFourCriticalAlphaTightRatePValues
public import ProofProject.RestartFourCriticalAlphaTightRateRatio0
public import ProofProject.RestartFourCriticalAlphaTightRateRatioAlpha0
public import ProofProject.RestartFourCriticalAlphaTightRateRatio1
public import ProofProject.RestartFourCriticalAlphaTightRateRatioAlpha1
public import ProofProject.RestartFourCriticalAlphaQTightNormalValues
public import ProofProject.RestartFourCriticalAlphaTightNormalAlphaPartials
public import ProofProject.RestartFourSpectralAlphaRateCells

@[expose] public section


namespace ProofProject
noncomputable section

macro "restart_four_critical_alpha_tight_rate_from_cells_certificate" : tactic =>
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
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

end
end ProofProject
