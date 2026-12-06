module

public import ProofProject.RestartFourCriticalAlphaQRateDifferenceArithmetic
public import ProofProject.RestartFourCriticalAlphaQNormalCells

@[expose] public section


/-!
# Exact scalar-cell bridge for the fixed-alpha restart-four q partial

The reduced residual jet is reorganized into the two normal jets multiplying
the two shared tangent-rate-difference jets.  This is exact algebra; no
numerical estimate enters this module.
-/

namespace ProofProject

noncomputable section

open RestartFourScalarJet

theorem restartFourCriticalResidualFixedAlphaQDeriv_eq_differenceCells
    (q a h0 h1 x0 x1 : ℝ) :
    restartFourCriticalResidualFixedAlphaQDerivArithmetic q a h0 h1 x0 x1 =
      restartFourCriticalResidualQDifferenceCellsArithmetic
        (restartFourDirectNormalPlusArithmetic q a x0)
        (restartFourDirectNormalPlusArithmetic q a x1)
        (restartFourDirectNormalPlusFixedAlphaQDerivArithmetic q a x0)
        (restartFourDirectNormalPlusFixedAlphaQDerivArithmetic q a x1)
        (restartFourTangentRatePlusArithmetic q a h0 h1 x0 x0
            (restartFourDeltaPlusArithmetic h0 h1 x0) -
          restartFourTangentRatePlusArithmetic q a h0 h1 x0 x1
            (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusArithmetic q a h0 h1 x1 x0
            (restartFourDeltaPlusArithmetic h0 h1 x0) -
          restartFourTangentRatePlusArithmetic q a h0 h1 x1 x1
            (restartFourDeltaPlusArithmetic h0 h1 x1))
        (restartFourTangentRatePlusFixedAlphaQDifferenceArithmetic
          q a h0 h1 x0 x0 x1)
        (restartFourTangentRatePlusFixedAlphaQDifferenceArithmetic
          q a h0 h1 x1 x0 x1) := by
  let jq : RestartFourScalarJet := ⟨q, 1⟩
  let ja : RestartFourScalarJet := ⟨a, 0⟩
  let jh0 : RestartFourScalarJet :=
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
  let jh1 : RestartFourScalarJet :=
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
  let jx0 : RestartFourScalarJet :=
    ⟨x0, restartFourPlusRootQDerivArithmetic x0⟩
  let jx1 : RestartFourScalarJet :=
    ⟨x1, restartFourPlusRootQDerivArithmetic x1⟩
  have h := congrArg RestartFourScalarJet.slope
    (restartFourResidualReducedJet_eq_normal_tangentDifferences
      jq ja jh0 jh1 jx0 jx1)
  simpa only [restartFourCriticalResidualFixedAlphaQDerivArithmetic,
    restartFourCriticalResidualQDifferenceCellsArithmetic,
    restartFourDirectNormalPlusFixedAlphaQDerivArithmetic,
    restartFourTangentRatePlusFixedAlphaQDifferenceArithmetic,
    restartFourDirectNormalPlusJet_value,
    restartFourTangentRatePlusDifferenceJet_value,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul,
    jq, ja, jh0, jh1, jx0, jx1] using h

end


end ProofProject
