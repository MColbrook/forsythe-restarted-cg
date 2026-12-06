module

public import ProofProject.RestartFourCriticalAlphaQQProductCellTactics
public import ProofProject.RestartFourCriticalAlphaTransportedCollar

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQSharperQBaseZValue0_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    restartFourQReducedBaseZValueArithmetic q a h0 h1 0 ∈
      Icc (103.522478 : ℝ) (103.522479 : ℝ) := by
  simp only [restartFourCriticalAlphaTransportLower,
    restartFourCriticalAlphaTransportUpper]
  restart_four_qpartial_qbase_value_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQSharperQBaseZSlope0_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    restartFourQReducedBaseZFixedAlphaQDerivArithmetic q a h0 h1 0 ∈
      Icc (-23.326216 : ℝ) (-23.326214 : ℝ) := by
  simp only [restartFourCriticalAlphaTransportLower,
    restartFourCriticalAlphaTransportUpper]
  restart_four_qpartial_qbase_slope_certificate

end
end ProofProject
