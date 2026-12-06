module

public import ProofProject.RestartFourCriticalAlphaQQPxBxSlope01

@[expose] public section


namespace ProofProject

noncomputable section

open Set

macro "restart_four_qpartial_q_product_scalar_certificate" : tactic =>
  `(tactic| simp only [
      restartFourQProductQScalarCellsArithmetic,
      restartFourQProductFromCellsJet,
      restartFourQScaledKernelFromCellsJet,
      restartFourPArithmeticValue,
      restartFourQArithmeticValue,
      restartFourQEndpointFixedAlphaQDerivArithmetic,
      restartFourQArithmeticJet,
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

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQQProductScalar01_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ bz ∈ Icc (-19485 / 1000 : ℝ) (-19484 / 1000 : ℝ),
    ∀ bzq ∈ Icc (11709 / 1000 : ℝ) (11711 / 1000 : ℝ),
    ∀ pxBx ∈ Icc (20350 / 1000 : ℝ) (20352 / 1000 : ℝ),
    ∀ pxBxq ∈ Icc (-44764 / 1000 : ℝ) (-44763 / 1000 : ℝ),
    restartFourQProductQScalarCellsArithmetic
        (restartFourPArithmeticValue 1)
        x0 (restartFourPlusRootQDerivArithmetic x0) 1
        (restartFourQArithmeticValue q 1)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 1)
        bz bzq pxBx pxBxq ∈ Icc (2568 : ℝ) (2569 : ℝ) := by
  restart_four_qpartial_q_product_scalar_certificate

end

end ProofProject
