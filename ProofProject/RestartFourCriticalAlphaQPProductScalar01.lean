module

public import ProofProject.RestartFourCriticalAlphaQPBaseXSlope01

@[expose] public section


namespace ProofProject

noncomputable section

open Set

macro "restart_four_qpartial_p_product_scalar_certificate" : tactic =>
  `(tactic| simp only [
      restartFourPProductQScalarCellsArithmetic,
      restartFourPProductFromCellsJet,
      restartFourPArithmeticValue,
      restartFourPValueFixedAlphaQDerivArithmetic,
      restartFourQArithmeticValue,
      restartFourQEndpointFixedAlphaQDerivArithmetic,
      restartFourPArithmeticJet,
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
theorem restartFourCriticalAlphaQPProductScalar01_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ bz ∈ Icc (-183872 / 1000 : ℝ) (-183871 / 1000 : ℝ),
    ∀ bzq ∈ Icc (-77 / 1000 : ℝ) (-765 / 10000 : ℝ),
    ∀ bx ∈ Icc (-204049 / 1000 : ℝ) (-204047 / 1000 : ℝ),
    ∀ bxq ∈ Icc (1468 / 1000 : ℝ) (1470 / 1000 : ℝ),
    restartFourPProductQScalarCellsArithmetic
        x0 (restartFourPlusRootQDerivArithmetic x0)
        (restartFourPArithmeticValue x0)
        (restartFourPValueFixedAlphaQDerivArithmetic x0)
        (restartFourPArithmeticValue 1)
        (restartFourQArithmeticValue q 1)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 1)
        bz bzq bx bxq 1 ∈ Icc (-1797563 : ℝ) (-1797528 : ℝ) := by
  restart_four_qpartial_p_product_scalar_certificate

end

end ProofProject
