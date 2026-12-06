module

public import ProofProject.RestartFourSpectralAlphaSlopeRateScalarCells

@[expose] public section


namespace ProofProject
noncomputable section
open Set

theorem restartFourTangentRateAlphaBranchCellSlope00_raw :
    ∀ px ∈ Icc (-51.139708 : ℝ) (-51.139707 : ℝ),
    ∀ pxSlope ∈ Icc (0.0210737 : ℝ) (0.0210739 : ℝ),
    ∀ rq ∈ Icc (-7.352885 : ℝ) (-7.352883 : ℝ),
    ∀ rqSlope ∈ Icc (-5.329 : ℝ) (-5.327 : ℝ),
    ∀ drq ∈ Icc (12.034217 : ℝ) (12.034219 : ℝ),
    ∀ drqSlope ∈ Icc (-23.09 : ℝ) (-23.07 : ℝ),
    ∀ normal ∈ Icc (-664.65721 : ℝ) (-664.65720 : ℝ),
    ∀ normalSlope ∈ Icc (-235.965 : ℝ) (-235.953 : ℝ),
    ∀ dnormal ∈ Icc (559.93575 : ℝ) (559.93576 : ℝ),
    ∀ dnormalSlope ∈ Icc (1218.614 : ℝ) (1218.646 : ℝ),
    ∀ dkp ∈ Icc (3447.3889 : ℝ) (3447.3891 : ℝ),
    ∀ dkpSlope ∈ Icc (-2499 : ℝ) (-2495 : ℝ),
    ∀ dkq ∈ Icc (-0.761007 : ℝ) (-0.7610064 : ℝ),
    ∀ dkqSlope ∈ Icc (-0.226 : ℝ) (-0.225 : ℝ),
    restartFourTangentRateDiagonalAlphaScalarCellSlopeArithmetic
      px pxSlope rq rqSlope drq drqSlope normal normalSlope
      dnormal dnormalSlope dkp dkpSlope dkq dkqSlope ∈
        Icc (38430 : ℝ) (38640 : ℝ) := by
  restart_four_alpha_slope_rate_scalar_certificate

end
end ProofProject
