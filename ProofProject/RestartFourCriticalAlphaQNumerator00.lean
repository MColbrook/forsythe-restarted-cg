module

public import ProofProject.RestartFourCriticalAlphaRateArithmetic

@[expose] public section


/-!
# Fixed-alpha q derivative of the restart-four (0,0) endpoint numerator

This is one leaf of the split q-partial certificate DAG.  Keeping each
endpoint numerator in its own module bounds the memory used by the kernel
replay.
-/

namespace ProofProject

noncomputable section

open Set

macro "restart_four_qpartial_numerator_cell_certificate" : tactic =>
  `(tactic| simp only [
      restartFourNumeratorPlusFixedAlphaQDerivArithmetic,
      restartFourNumeratorPlusJet,
      restartFourPScaledKernelJet,
      restartFourQScaledKernelPlusJet,
      restartFourDirectNormalPlusJet,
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQNumerator00_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNumeratorPlusFixedAlphaQDerivArithmetic
        q a h0 h1 x0 0 ∈ Icc (1247191 : ℝ) (1247226 : ℝ) := by
  restart_four_qpartial_numerator_cell_certificate

end

end ProofProject
