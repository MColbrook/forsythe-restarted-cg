module

public import ProofProject.RestartFourCriticalAlphaQTightQBaseZ0
public import ProofProject.RestartFourCriticalAlphaQQProductScalar01

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightQProductScalar00_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    ∀ bz ∈ Icc (10352247 / 100000 : ℝ) (10352269 / 100000 : ℝ),
    ∀ bzq ∈ Icc (-2332622 / 100000 : ℝ) (-2332620 / 100000 : ℝ),
    ∀ pxBx ∈ Icc (20350973 / 1000000 : ℝ) (20350975 / 1000000 : ℝ),
    ∀ pxBxq ∈ Icc (-4476320 / 100000 : ℝ) (-4476318 / 100000 : ℝ),
    restartFourQProductQScalarCellsArithmetic
        (restartFourPArithmeticValue 0)
        x0 (restartFourPlusRootQDerivArithmetic x0) 0
        (restartFourQArithmeticValue q 0)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q 0)
        bz bzq pxBx pxBxq ∈ Icc (-531992 / 100 : ℝ) (-531990 / 100 : ℝ) := by
  restart_four_qpartial_q_product_scalar_certificate

end
end ProofProject
