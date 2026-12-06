module

public import ProofProject.RestartFourCriticalAlphaQQProductCellsArithmetic

@[expose] public section


namespace ProofProject

macro "restart_four_qpartial_qbase_value_certificate" : tactic =>
  `(tactic| simp only [
      restartFourQReducedBaseZValueArithmetic,
      restartFourQPxBxValueArithmetic,
      restartFourQReducedBaseZJet,
      restartFourQPxBxJet,
      restartFourReducedBaseJet,
      restartFourDeltaQuotientJet,
      restartFourDeltaPlusJet,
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

macro "restart_four_qpartial_qbase_slope_certificate" : tactic =>
  `(tactic| simp only [
      restartFourQReducedBaseZFixedAlphaQDerivArithmetic,
      restartFourQPxBxFixedAlphaQDerivArithmetic,
      restartFourQReducedBaseZJet,
      restartFourQPxBxJet,
      restartFourReducedBaseJet,
      restartFourDeltaQuotientJet,
      restartFourDeltaPlusJet,
      restartFourPArithmeticJet,
      restartFourQArithmeticJet,
      restartFourMinusRootQDerivArithmetic,
      restartFourPlusRootQDerivArithmetic,
      restartFourMinusParameterDerivativeArithmetic,
      restartFourPlusParameterDerivativeArithmetic,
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
