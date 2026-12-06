module

public import ProofProject.RestartFourCriticalAlphaQNormalRatioCellsArithmetic

@[expose] public section


namespace ProofProject

macro "restart_four_qpartial_ratio_value_certificate" : tactic =>
  `(tactic| simp only [
      restartFourDeltaDifferenceRatioValueArithmetic,
      restartFourDeltaDifferenceRatioJet,
      restartFourDeltaQuotientJet,
      restartFourPArithmeticJet,
      restartFourQArithmeticJet,
      RestartFourScalarJet.const,
      RestartFourScalarJet.add,
      RestartFourScalarJet.neg,
      RestartFourScalarJet.sub,
      RestartFourScalarJet.mul,
      RestartFourScalarJet.div,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

macro "restart_four_qpartial_ratio_slope_certificate" : tactic =>
  `(tactic| simp only [
      restartFourDeltaDifferenceRatioFixedAlphaQDerivArithmetic,
      restartFourDeltaDifferenceRatioJet,
      restartFourDeltaQuotientJet,
      restartFourPArithmeticJet,
      restartFourQArithmeticJet,
      restartFourMinusRootQDerivArithmetic,
      restartFourMinusParameterDerivativeArithmetic,
      restartFourRDerivativeArithmetic,
      restartFourRArithmetic,
      RestartFourScalarJet.const,
      RestartFourScalarJet.add,
      RestartFourScalarJet.neg,
      RestartFourScalarJet.sub,
      RestartFourScalarJet.mul,
      RestartFourScalarJet.div,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

end ProofProject
