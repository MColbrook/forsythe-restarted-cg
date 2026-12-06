module

public import ProofProject.RestartFourSpectralAlphaSlopeRate01
public import ProofProject.RestartFourSpectralAlphaSlopeKernelQOffDiagonalTight

@[expose] public section


namespace ProofProject
noncomputable section
open Set

theorem restartFourTangentRateAlphaBranchCellSlope10_raw :
    ∀ px ∈ Icc (-51.139708 : ℝ) (-51.139707 : ℝ),
    ∀ pxSlope ∈ Icc (0.0210737 : ℝ) (0.0210739 : ℝ),
    ∀ py ∈ Icc (0.0052992849 : ℝ) (0.0052992850 : ℝ),
    ∀ pySlope ∈ Icc (0.0013101 : ℝ) (0.0013104 : ℝ),
    ∀ rq ∈ Icc (10.245174 : ℝ) (10.245177 : ℝ),
    ∀ rqSlope ∈ Icc (3.052 : ℝ) (3.055 : ℝ),
    ∀ drq ∈ Icc (-7.387356 : ℝ) (-7.387353 : ℝ),
    ∀ drqSlope ∈ Icc (40.70 : ℝ) (40.73 : ℝ),
    ∀ normal ∈ Icc (-664.65721 : ℝ) (-664.65720 : ℝ),
    ∀ normalSlope ∈ Icc (-235.965 : ℝ) (-235.953 : ℝ),
    ∀ dnormal ∈ Icc (559.93575 : ℝ) (559.93576 : ℝ),
    ∀ dnormalSlope ∈ Icc (1218.614 : ℝ) (1218.646 : ℝ),
    ∀ dkp ∈ Icc (3.1550252 : ℝ) (3.1550257 : ℝ),
    ∀ dkpSlope ∈ Icc (-1.1378 : ℝ) (-1.1373 : ℝ),
    ∀ dkq ∈ Icc (-2.5772894 : ℝ) (-2.5772889 : ℝ),
    ∀ dkqSlope ∈ Icc (3.8735 : ℝ) (3.8742 : ℝ),
    restartFourTangentRateOffDiagonalAlphaScalarCellSlopeArithmetic
      px pxSlope py pySlope rq rqSlope drq drqSlope normal normalSlope
      dnormal dnormalSlope dkp dkpSlope dkq dkqSlope ∈
        Icc (-219180 : ℝ) (-218970 : ℝ) := by
  restart_four_alpha_slope_rate_scalar_certificate

end
end ProofProject
