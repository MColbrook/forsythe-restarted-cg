module

public import ProofProject.RestartFourCriticalAlphaQTightPBaseX1
public import ProofProject.RestartFourCriticalAlphaQPProductScalar01

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightPProductScalar01_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ bz ∈ Icc (-183871796 / 1000000 : ℝ) (-183871795 / 1000000 : ℝ),
    ∀ bzq ∈ Icc (-76737 / 1000000 : ℝ) (-76734 / 1000000 : ℝ),
    ∀ bx ∈ Icc (-204047953 / 1000000 : ℝ) (-204047952 / 1000000 : ℝ),
    ∀ bxq ∈ Icc (1468882 / 1000000 : ℝ) (1468885 / 1000000 : ℝ),
    restartFourPProductQScalarCellsArithmetic
        x0 (restartFourPlusRootQDerivArithmetic x0)
        (restartFourPArithmeticValue x0)
        (restartFourPValueFixedAlphaQDerivArithmetic x0)
        (restartFourPArithmeticValue 1)
        (restartFourQArithmeticValue q 1)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 1)
        bz bzq bx bxq 1 ∈ Icc (-17975492 / 10 : ℝ) (-17975489 / 10 : ℝ) := by
  restart_four_qpartial_p_product_scalar_certificate

end
end ProofProject
