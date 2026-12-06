module

public import ProofProject.RestartFourSpectralAlphaSlopeRateArithmetic

@[expose] public section


namespace ProofProject

noncomputable section

open Set

macro "restart_four_alpha_slope_rate_common_certificate" : tactic =>
  `(tactic| simp only [
      restartFourPValueAlphaBranchSlopeArithmetic,
      restartFourDeltaRatioAlphaBranchSlopeArithmetic,
      restartFourDeltaRatioAlphaDerivBranchSlopeArithmetic,
      restartFourDeltaRatioAlphaBranchJet,
      restartFourDeltaRatioAlphaDerivBranchJet,
      restartFourDeltaQuotientAlphaDerivJet,
      restartFourDeltaQuotientJet, restartFourDeltaPlusJet,
      restartFourPArithmeticDerivJet,
      restartFourQArithmeticDerivJet,
      restartFourPArithmeticJet, restartFourQArithmeticJet,
      restartFourPlusRootQDerivArithmetic,
      restartFourMinusRootQDerivArithmetic,
      restartFourMinusParameterDerivativeArithmetic,
      restartFourPlusParameterDerivativeArithmetic,
      restartFourRDerivativeArithmetic, restartFourRArithmetic,
      restartFourCriticalAlphaTransportLower,
      restartFourCriticalAlphaTransportUpper,
      RestartFourScalarJet.const, RestartFourScalarJet.add,
      RestartFourScalarJet.neg, RestartFourScalarJet.sub,
      RestartFourScalarJet.mul, RestartFourScalarJet.div,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

theorem restartFourPValueAlphaBranchSlope0_raw :
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourPValueAlphaBranchSlopeArithmetic x0 ∈
      Icc (0.0210737 : ℝ) (0.0210739 : ℝ) := by
  restart_four_alpha_slope_rate_common_certificate

theorem restartFourPValueAlphaBranchSlope1_raw :
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourPValueAlphaBranchSlopeArithmetic x1 ∈
      Icc (0.0013101 : ℝ) (0.0013104 : ℝ) := by
  restart_four_alpha_slope_rate_common_certificate

end


end ProofProject
