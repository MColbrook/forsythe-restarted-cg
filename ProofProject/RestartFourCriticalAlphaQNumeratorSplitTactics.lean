module

public import ProofProject.RestartFourCriticalAlphaQNumeratorSplitArithmetic

@[expose] public section


namespace ProofProject

macro "restart_four_qpartial_numerator_p_product_certificate" : tactic =>
  `(tactic| simp only [
      restartFourNumeratorPProductFixedAlphaQDerivArithmetic,
      restartFourNumeratorPProductJet,
      restartFourPScaledKernelJet,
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

macro "restart_four_qpartial_numerator_q_product_certificate" : tactic =>
  `(tactic| simp only [
      restartFourNumeratorQProductFixedAlphaQDerivArithmetic,
      restartFourNumeratorQProductJet,
      restartFourQScaledKernelPlusJet,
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

macro "restart_four_qpartial_numerator_normal_ratio_certificate" : tactic =>
  `(tactic| simp only [
      restartFourNumeratorNormalRatioProductFixedAlphaQDerivArithmetic,
      restartFourNumeratorNormalRatioProductJet,
      restartFourDirectNormalPlusJet,
      restartFourDeltaQuotientJet,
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

macro "restart_four_qpartial_numerator_vc_certificate" : tactic =>
  `(tactic| simp only [
      restartFourNumeratorVCFixedAlphaQDerivArithmetic,
      restartFourNumeratorVCJet,
      restartFourVCJet,
      restartFourPArithmeticJet,
      restartFourPlusRootQDerivArithmetic,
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
