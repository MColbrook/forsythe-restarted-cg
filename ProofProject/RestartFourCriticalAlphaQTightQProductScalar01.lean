module

public import ProofProject.RestartFourCriticalAlphaQTightQBaseX1
public import ProofProject.RestartFourCriticalAlphaQQProductScalar01

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightQProductScalar01_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ bz ∈ Icc (-1948459 / 100000 : ℝ) (-1948457 / 100000 : ℝ),
    ∀ bzq ∈ Icc (1170960 / 100000 : ℝ) (1170964 / 100000 : ℝ),
    ∀ pxBx ∈ Icc (20350973 / 1000000 : ℝ) (20350975 / 1000000 : ℝ),
    ∀ pxBxq ∈ Icc (-4476320 / 100000 : ℝ) (-4476318 / 100000 : ℝ),
    restartFourQProductQScalarCellsArithmetic
        (restartFourPArithmeticValue 1)
        x0 (restartFourPlusRootQDerivArithmetic x0) 1
        (restartFourQArithmeticValue q 1)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 1)
        bz bzq pxBx pxBxq ∈ Icc (2568294 / 1000 : ℝ) (2568296 / 1000 : ℝ) := by
  restart_four_qpartial_q_product_scalar_certificate

end
end ProofProject
