module

public import ProofProject.RestartFourSpectralAlphaSlopeKernelArithmetic

@[expose] public section


/-!
# Total-q slope of the first diagonal P alpha kernel

This is one of the six cancellation-preserving scalar leaves needed for the
four tangent-alpha branch slopes.
-/

namespace ProofProject

noncomputable section

open Set

macro "restart_four_alpha_slope_kernel_certificate" : tactic =>
  `(tactic| simp only [
      restartFourPDiagonalKernelAlphaBranchSlopeArithmetic,
      restartFourQDiagonalKernelAlphaBranchSlopeArithmetic,
      restartFourPOffDiagonalKernelAlphaBranchSlopeArithmetic,
      restartFourQOffDiagonalKernelAlphaBranchSlopeArithmetic,
      restartFourPDiagonalKernelAlphaBranchJet,
      restartFourQDiagonalKernelAlphaBranchJet,
      restartFourPOffDiagonalKernelAlphaBranchJet,
      restartFourQOffDiagonalKernelAlphaBranchJet,
      restartFourPDiagonalKernelAlphaCellJet,
      restartFourQDiagonalKernelAlphaCellJet,
      restartFourPOffDiagonalKernelAlphaCellJet,
      restartFourQOffDiagonalKernelAlphaCellJet,
      restartFourReducedBaseZAlphaDerivCellJet,
      restartFourReducedBaseAlphaDerivJet,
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

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem restartFourPDiagonalKernelAlphaBranchSlope0_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourPDiagonalKernelAlphaBranchSlopeArithmetic
        q a alphaSlope h0 h1 x0 ∈ Icc (-2499 : ℝ) (-2495 : ℝ) := by
  restart_four_alpha_slope_kernel_certificate

end

end ProofProject
