module

public import ProofProject.RestartFourCriticalAlphaQBasicCells
public import ProofProject.RestartFourCriticalAlphaDerivativeCertificate

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightD0Value_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    restartFourDeltaQuotientArithmetic q h0 h1 0 ∈
      Icc (-191694055 / 10000000 : ℝ) (-191694054 / 10000000 : ℝ) := by
  restart_four_delta_quotient_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightD1Value_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    restartFourDeltaQuotientArithmetic q h0 h1 1 ∈
      Icc (278981399 / 10000000 : ℝ) (278981400 / 10000000 : ℝ) := by
  restart_four_delta_quotient_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightDX0Value_raw :
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourDeltaPlusArithmetic h0 h1 x0 ∈
      Icc (-3417331 / 10000000 : ℝ) (-3417330 / 10000000 : ℝ) := by
  simp only [restartFourDeltaPlusArithmetic, restartFourC]
  set_option leancert.trust "kernel" in checked_multivariate_mem

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightDX1Value_raw :
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourDeltaPlusArithmetic h0 h1 x1 ∈
      Icc (-2265996 / 10000000 : ℝ) (-2265995 / 10000000 : ℝ) := by
  simp only [restartFourDeltaPlusArithmetic, restartFourC]
  set_option leancert.trust "kernel" in checked_multivariate_mem

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightD0Slope_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    restartFourDeltaQuotientFixedAlphaQDerivArithmetic q h0 h1 0 ∈
      Icc (6320527 / 100000000 : ℝ) (6320528 / 100000000 : ℝ) := by
  restart_four_qpartial_delta_slope_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightD1Slope_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    restartFourDeltaQuotientFixedAlphaQDerivArithmetic q h0 h1 1 ∈
      Icc (5580015 / 100000000 : ℝ) (5580016 / 100000000 : ℝ) := by
  restart_four_qpartial_delta_slope_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightDX0Slope_raw :
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourDeltaPlusFixedAlphaQDerivArithmetic h0 h1 x0 ∈
      Icc (7143347 / 10000000 : ℝ) (7143348 / 10000000 : ℝ) := by
  restart_four_qpartial_delta_slope_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQTightDX1Slope_raw :
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourDeltaPlusFixedAlphaQDerivArithmetic h0 h1 x1 ∈
      Icc (-561826 / 10000000 : ℝ) (-561825 / 10000000 : ℝ) := by
  restart_four_qpartial_delta_slope_certificate

end
end ProofProject
