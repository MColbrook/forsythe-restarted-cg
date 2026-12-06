module

public import ProofProject.RestartFourCriticalRateCertificate
public import ProofProject.RestartFourCriticalAlphaTransportedCollar

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightNumeratorValue00_raw :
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
    restartFourNumeratorPlusArithmetic q a h0 h1 x0 0 ∈
      Icc (-2294520237 / 1000 : ℝ) (-2294520236 / 1000 : ℝ) := by
  simp only [restartFourCriticalAlphaTransportLower,
    restartFourCriticalAlphaTransportUpper]
  restart_four_rate_cell_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightNumeratorValue01_raw :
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
    restartFourNumeratorPlusArithmetic q a h0 h1 x0 1 ∈
      Icc (5152333775 / 1000 : ℝ) (5152333776 / 1000 : ℝ) := by
  simp only [restartFourCriticalAlphaTransportLower,
    restartFourCriticalAlphaTransportUpper]
  restart_four_rate_cell_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightNumeratorValue10_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorPlusArithmetic q a h0 h1 x1 0 ∈
      Icc (-15824417 / 100000 : ℝ) (-15824415 / 100000 : ℝ) := by
  simp only [restartFourCriticalAlphaTransportLower,
    restartFourCriticalAlphaTransportUpper]
  restart_four_rate_cell_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightNumeratorValue11_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorPlusArithmetic q a h0 h1 x1 1 ∈
      Icc (7513789 / 100000 : ℝ) (7513791 / 100000 : ℝ) := by
  simp only [restartFourCriticalAlphaTransportLower,
    restartFourCriticalAlphaTransportUpper]
  restart_four_rate_cell_certificate

end
end ProofProject
