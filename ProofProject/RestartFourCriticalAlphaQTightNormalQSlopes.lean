module

public import ProofProject.RestartFourCriticalAlphaQTightNormalValues
public import ProofProject.RestartFourCriticalAlphaQNormalCells

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightNormalQSlope0_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourDirectNormalPlusFixedAlphaQDerivArithmetic q a x0 ∈
      Icc (1844382 / 10000000 : ℝ) (1844384 / 10000000 : ℝ) := by
  simp only [restartFourCriticalAlphaTransportLower,
    restartFourCriticalAlphaTransportUpper]
  restart_four_qpartial_normal_cell_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightNormalQSlope1_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourDirectNormalPlusFixedAlphaQDerivArithmetic q a x1 ∈
      Icc (358725 / 10000000 : ℝ) (358726 / 10000000 : ℝ) := by
  simp only [restartFourCriticalAlphaTransportLower,
    restartFourCriticalAlphaTransportUpper]
  restart_four_qpartial_normal_cell_certificate

end
end ProofProject
