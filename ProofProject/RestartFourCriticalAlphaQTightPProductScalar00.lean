module

public import ProofProject.RestartFourCriticalAlphaQTightPBaseZ0
public import ProofProject.RestartFourCriticalAlphaQPProductScalar01

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightPProductScalar00_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ bz ∈ Icc (-55289548 / 1000000 : ℝ) (-55289546 / 1000000 : ℝ),
    ∀ bzq ∈ Icc (219813 / 1000000 : ℝ) (219817 / 1000000 : ℝ),
    ∀ bx ∈ Icc (-204047953 / 1000000 : ℝ) (-204047952 / 1000000 : ℝ),
    ∀ bxq ∈ Icc (1468882 / 1000000 : ℝ) (1468885 / 1000000 : ℝ),
    restartFourPProductQScalarCellsArithmetic
        x0 (restartFourPlusRootQDerivArithmetic x0)
        (restartFourPArithmeticValue x0)
        (restartFourPValueFixedAlphaQDerivArithmetic x0)
        (restartFourPArithmeticValue 0)
        (restartFourQArithmeticValue q 0)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 0)
        bz bzq bx bxq 0 ∈ Icc (1252526 : ℝ) (1252527 : ℝ) := by
  restart_four_qpartial_p_product_scalar_certificate

end
end ProofProject
