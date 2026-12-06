module

public import ProofProject.RestartFourCriticalAlphaQTightPProductScalar00

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightPProductScalar10_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ bz ∈ Icc (-55289548 / 1000000 : ℝ) (-55289546 / 1000000 : ℝ),
    ∀ bzq ∈ Icc (219813 / 1000000 : ℝ) (219817 / 1000000 : ℝ),
    ∀ bx ∈ Icc (3519144 / 10000000 : ℝ) (3519145 / 10000000 : ℝ),
    ∀ bxq ∈ Icc (873388 / 10000000 : ℝ) (873390 / 10000000 : ℝ),
    restartFourPProductQScalarCellsArithmetic
        x1 (restartFourPlusRootQDerivArithmetic x1)
        (restartFourPArithmeticValue x1)
        (restartFourPValueFixedAlphaQDerivArithmetic x1)
        (restartFourPArithmeticValue 0)
        (restartFourQArithmeticValue q 0)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 0)
        bz bzq bx bxq 0 ∈ Icc (-1083 / 100000 : ℝ) (-1081 / 100000 : ℝ) := by
  restart_four_qpartial_p_product_scalar_certificate

end
end ProofProject
