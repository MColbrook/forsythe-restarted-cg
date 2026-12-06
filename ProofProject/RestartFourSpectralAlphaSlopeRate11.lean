module

public import ProofProject.RestartFourSpectralAlphaSlopeRate10

@[expose] public section


namespace ProofProject
noncomputable section
open Set

theorem restartFourTangentRateAlphaBranchCellSlope11_raw :
    ∀ px ∈ Icc (0.0052992849 : ℝ) (0.0052992850 : ℝ),
    ∀ pxSlope ∈ Icc (0.0013101 : ℝ) (0.0013104 : ℝ),
    ∀ rq ∈ Icc (10.245174 : ℝ) (10.245177 : ℝ),
    ∀ rqSlope ∈ Icc (3.052 : ℝ) (3.055 : ℝ),
    ∀ drq ∈ Icc (-7.387356 : ℝ) (-7.387353 : ℝ),
    ∀ drqSlope ∈ Icc (40.70 : ℝ) (40.73 : ℝ),
    ∀ normal ∈ Icc (0.0770325 : ℝ) (0.0770326 : ℝ),
    ∀ normalSlope ∈ Icc (-0.047719 : ℝ) (-0.047716 : ℝ),
    ∀ dnormal ∈ Icc (0.1982059 : ℝ) (0.1982060 : ℝ),
    ∀ dnormalSlope ∈ Icc (-0.389461 : ℝ) (-0.389450 : ℝ),
    ∀ dkp ∈ Icc (1.0515973 : ℝ) (1.0515979 : ℝ),
    ∀ dkpSlope ∈ Icc (-0.207 : ℝ) (-0.206 : ℝ),
    ∀ dkq ∈ Icc (-1591.0061 : ℝ) (-1591.0058 : ℝ),
    ∀ dkqSlope ∈ Icc (-2002 : ℝ) (-1991 : ℝ),
    restartFourTangentRateDiagonalAlphaScalarCellSlopeArithmetic
      px pxSlope rq rqSlope drq drqSlope normal normalSlope
      dnormal dnormalSlope dkp dkpSlope dkq dkqSlope ∈
        Icc (4.27 : ℝ) (4.35 : ℝ) := by
  restart_four_alpha_slope_rate_scalar_certificate

end
end ProofProject
