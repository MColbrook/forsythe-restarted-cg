module

public import ProofProject.RestartFourCriticalAlphaQTightQBaseZ1

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightQPxBxValue0_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourQPxBxValueArithmetic q a h0 h1 x0 ∈
      Icc (20350973 / 1000000 : ℝ) (20350975 / 1000000 : ℝ) := by
  simp only [restartFourCriticalAlphaTransportLower,
    restartFourCriticalAlphaTransportUpper]
  restart_four_qpartial_qbase_value_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightQPxBxSlope0_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourQPxBxFixedAlphaQDerivArithmetic q a h0 h1 x0 ∈
      Icc (-4476320 / 100000 : ℝ) (-4476318 / 100000 : ℝ) := by
  simp only [restartFourCriticalAlphaTransportLower,
    restartFourCriticalAlphaTransportUpper]
  restart_four_qpartial_qbase_slope_certificate

end
end ProofProject
