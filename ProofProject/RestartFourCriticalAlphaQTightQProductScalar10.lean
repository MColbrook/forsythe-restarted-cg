module

public import ProofProject.RestartFourCriticalAlphaQTightQProductScalar00

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightQProductScalar10_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    ∀ bz ∈ Icc (10352247 / 100000 : ℝ) (10352269 / 100000 : ℝ),
    ∀ bzq ∈ Icc (-2332622 / 100000 : ℝ) (-2332620 / 100000 : ℝ),
    ∀ pxBx ∈ Icc (1208897 / 1000000 : ℝ) (1208898 / 1000000 : ℝ),
    ∀ pxBxq ∈ Icc (55933 / 100000 : ℝ) (55934 / 100000 : ℝ),
    restartFourQProductQScalarCellsArithmetic
        (restartFourPArithmeticValue 0)
        x1 (restartFourPlusRootQDerivArithmetic x1) 0
        (restartFourQArithmeticValue q 0)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 0)
        bz bzq pxBx pxBxq ∈ Icc (-49880 / 1000 : ℝ) (-49877 / 1000 : ℝ) := by
  restart_four_qpartial_q_product_scalar_certificate

end
end ProofProject
