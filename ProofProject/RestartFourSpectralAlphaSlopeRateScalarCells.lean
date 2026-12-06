module

public import ProofProject.RestartFourSpectralAlphaSlopeRateCommon1
public import ProofProject.RestartFourCriticalAlphaTightRateCellTactic

@[expose] public section


namespace ProofProject

noncomputable section

open RestartFourScalarJet

def restartFourTangentRateDiagonalAlphaScalarCellSlopeArithmetic
    (px pxSlope rq rqSlope drq drqSlope normal normalSlope
      dnormal dnormalSlope dkp dkpSlope dkq dkqSlope : ℝ) : ℝ :=
  (restartFourTangentRateDiagonalAlphaScalarCellJet
    ⟨px, pxSlope⟩ ⟨rq, rqSlope⟩ ⟨drq, drqSlope⟩
    ⟨normal, normalSlope⟩ ⟨dnormal, dnormalSlope⟩
    ⟨dkp, dkpSlope⟩ ⟨dkq, dkqSlope⟩).slope

def restartFourTangentRateOffDiagonalAlphaScalarCellSlopeArithmetic
    (px pxSlope py pySlope rq rqSlope drq drqSlope normal normalSlope
      dnormal dnormalSlope dkp dkpSlope dkq dkqSlope : ℝ) : ℝ :=
  (restartFourTangentRateOffDiagonalAlphaScalarCellJet
    ⟨px, pxSlope⟩ ⟨py, pySlope⟩
    ⟨rq, rqSlope⟩ ⟨drq, drqSlope⟩
    ⟨normal, normalSlope⟩ ⟨dnormal, dnormalSlope⟩
    ⟨dkp, dkpSlope⟩ ⟨dkq, dkqSlope⟩).slope

macro "restart_four_alpha_slope_rate_scalar_certificate" : tactic =>
  `(tactic| simp only [
      restartFourTangentRateDiagonalAlphaScalarCellSlopeArithmetic,
      restartFourTangentRateOffDiagonalAlphaScalarCellSlopeArithmetic,
      restartFourTangentRateDiagonalAlphaScalarCellJet,
      restartFourTangentRateOffDiagonalAlphaScalarCellJet,
      RestartFourScalarJet.const, RestartFourScalarJet.add,
      RestartFourScalarJet.neg, RestartFourScalarJet.sub,
      RestartFourScalarJet.mul, RestartFourScalarJet.div,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

end


end ProofProject
