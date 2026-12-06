module

public import ProofProject.RestartFourSpectralAlphaSlopeRateCommon0

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem restartFourDeltaRatioAlphaBranchSlope1_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourDeltaRatioAlphaBranchSlopeArithmetic
        q a alphaSlope h0 h1 x1 ∈ Icc (3.052 : ℝ) (3.055 : ℝ) := by
  restart_four_alpha_slope_rate_common_certificate

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem restartFourDeltaRatioAlphaDerivBranchSlope1_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourDeltaRatioAlphaDerivBranchSlopeArithmetic
        q a alphaSlope h0 h1 x1 ∈ Icc (40.70 : ℝ) (40.73 : ℝ) := by
  restart_four_alpha_slope_rate_common_certificate

end


end ProofProject
