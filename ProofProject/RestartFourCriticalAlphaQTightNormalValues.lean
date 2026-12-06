module

public import ProofProject.RestartFourCriticalAlphaDerivativeCertificate
public import ProofProject.RestartFourCriticalAlphaTransportedCollar

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightNormalValue0_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourDirectNormalPlusArithmetic q a x0 ∈
      Icc (-66465721 / 100000 : ℝ) (-66465720 / 100000 : ℝ) := by
  simp only [restartFourCriticalAlphaTransportLower,
    restartFourCriticalAlphaTransportUpper]
  restart_four_normal_jet_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightNormalValue1_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourDirectNormalPlusArithmetic q a x1 ∈
      Icc (770325 / 10000000 : ℝ) (770326 / 10000000 : ℝ) := by
  simp only [restartFourCriticalAlphaTransportLower,
    restartFourCriticalAlphaTransportUpper]
  restart_four_normal_jet_certificate

end
end ProofProject
