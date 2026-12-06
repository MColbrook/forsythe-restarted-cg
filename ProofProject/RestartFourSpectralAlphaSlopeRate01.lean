module

public import ProofProject.RestartFourSpectralAlphaSlopeRate00

@[expose] public section


namespace ProofProject
noncomputable section
open Set

theorem restartFourTangentRateAlphaBranchCellSlope01_raw :
    ∀ px ∈ Icc (0.0052992849 : ℝ) (0.0052992850 : ℝ),
    ∀ pxSlope ∈ Icc (0.0013101 : ℝ) (0.0013104 : ℝ),
    ∀ py ∈ Icc (-51.139708 : ℝ) (-51.139707 : ℝ),
    ∀ pySlope ∈ Icc (0.0210737 : ℝ) (0.0210739 : ℝ),
    ∀ rq ∈ Icc (-7.352885 : ℝ) (-7.352883 : ℝ),
    ∀ rqSlope ∈ Icc (-5.329 : ℝ) (-5.327 : ℝ),
    ∀ drq ∈ Icc (12.034217 : ℝ) (12.034219 : ℝ),
    ∀ drqSlope ∈ Icc (-23.09 : ℝ) (-23.07 : ℝ),
    ∀ normal ∈ Icc (0.0770325 : ℝ) (0.0770326 : ℝ),
    ∀ normalSlope ∈ Icc (-0.047719 : ℝ) (-0.047716 : ℝ),
    ∀ dnormal ∈ Icc (0.1982059 : ℝ) (0.1982060 : ℝ),
    ∀ dnormalSlope ∈ Icc (-0.389461 : ℝ) (-0.389450 : ℝ),
    ∀ dkp ∈ Icc (3.1550252 : ℝ) (3.1550257 : ℝ),
    ∀ dkpSlope ∈ Icc (-1.139 : ℝ) (-1.136 : ℝ),
    ∀ dkq ∈ Icc (-2.5772894 : ℝ) (-2.5772889 : ℝ),
    ∀ dkqSlope ∈ Icc (3.873 : ℝ) (3.875 : ℝ),
    restartFourTangentRateOffDiagonalAlphaScalarCellSlopeArithmetic
      px pxSlope py pySlope rq rqSlope drq drqSlope normal normalSlope
      dnormal dnormalSlope dkp dkpSlope dkq dkqSlope ∈
        Icc (18.88 : ℝ) (18.95 : ℝ) := by
  restart_four_alpha_slope_rate_scalar_certificate

end
end ProofProject
