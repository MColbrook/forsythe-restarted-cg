module

public import ProofProject.RestartFourSpectralAlphaSlopeRateCommonP

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem restartFourDeltaRatioAlphaBranchSlope0_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourDeltaRatioAlphaBranchSlopeArithmetic
        q a alphaSlope h0 h1 x0 ∈ Icc (-5.329 : ℝ) (-5.327 : ℝ) := by
  restart_four_alpha_slope_rate_common_certificate

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem restartFourDeltaRatioAlphaDerivBranchSlope0_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourDeltaRatioAlphaDerivBranchSlopeArithmetic
        q a alphaSlope h0 h1 x0 ∈ Icc (-23.09 : ℝ) (-23.07 : ℝ) := by
  restart_four_alpha_slope_rate_common_certificate

end


end ProofProject
