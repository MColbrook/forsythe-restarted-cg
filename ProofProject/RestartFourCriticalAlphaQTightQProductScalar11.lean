module

public import ProofProject.RestartFourCriticalAlphaQTightQProductScalar01

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightQProductScalar11_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ bz ∈ Icc (-1948459 / 100000 : ℝ) (-1948457 / 100000 : ℝ),
    ∀ bzq ∈ Icc (1170960 / 100000 : ℝ) (1170964 / 100000 : ℝ),
    ∀ pxBx ∈ Icc (1208897 / 1000000 : ℝ) (1208898 / 1000000 : ℝ),
    ∀ pxBxq ∈ Icc (55933 / 100000 : ℝ) (55934 / 100000 : ℝ),
    restartFourQProductQScalarCellsArithmetic
        (restartFourPArithmeticValue 1)
        x1 (restartFourPlusRootQDerivArithmetic x1) 1
        (restartFourQArithmeticValue q 1)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 1)
        bz bzq pxBx pxBxq ∈ Icc (26464 / 1000 : ℝ) (26466 / 1000 : ℝ) := by
  restart_four_qpartial_q_product_scalar_certificate

end
end ProofProject
