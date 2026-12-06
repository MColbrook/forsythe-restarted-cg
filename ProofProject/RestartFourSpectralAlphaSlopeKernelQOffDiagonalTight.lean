module

public import ProofProject.RestartFourSpectralAlphaSlopeKernelPOffDiagonalTight

@[expose] public section


namespace ProofProject
noncomputable section
open Set

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem restartFourQOffDiagonalKernelAlphaBranchSlope01_tight_raw :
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
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourQOffDiagonalKernelAlphaBranchSlopeArithmetic
      q a alphaSlope h0 h1 x0 x1 ∈
        Icc (3.8735 : ℝ) (3.8742 : ℝ) := by
  restart_four_alpha_slope_kernel_certificate

end
end ProofProject
