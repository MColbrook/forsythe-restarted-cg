module

public import ProofProject.RestartFourCriticalAlphaTransportedCollar
public import ProofProject.RestartFourSpectralAlphaRateCells

@[expose] public section


namespace ProofProject
noncomputable section
open Set

theorem restartFourCriticalAlphaTightRatePValue0_raw :
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourPArithmeticValue x0 ∈
      Icc (-51.139708 : ℝ) (-51.139707 : ℝ) := by
  restart_four_alpha_rate_pvalue_certificate

theorem restartFourCriticalAlphaTightRatePValue1_raw :
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourPArithmeticValue x1 ∈
      Icc (0.0052992849 : ℝ) (0.0052992850 : ℝ) := by
  restart_four_alpha_rate_pvalue_certificate

end
end ProofProject
