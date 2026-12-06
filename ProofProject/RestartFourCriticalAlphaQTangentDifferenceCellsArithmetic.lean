module

public import ProofProject.RestartFourCriticalAlphaQRateDifferenceArithmetic
public import ProofProject.RestartFourCriticalAlphaQBasicCells
public import ProofProject.RestartFourCriticalAlphaQNumerator01Split
public import ProofProject.RestartFourCriticalAlphaQNumerator11Split

@[expose] public section


namespace ProofProject

noncomputable section

open RestartFourScalarJet

def restartFourTangentRateDifferenceQScalarCellsArithmetic
    (d0 d0q d1 d1q dy0 dy0q dy1 dy1q
      y0 y0q y1 y1q n0 n0q n1 n1q : ℝ) : ℝ :=
  (restartFourTangentRateDifferenceFromCellsJet
    ⟨d0, d0q⟩ ⟨d1, d1q⟩ ⟨dy0, dy0q⟩ ⟨dy1, dy1q⟩
    ⟨y0, y0q⟩ ⟨y1, y1q⟩ ⟨n0, n0q⟩ ⟨n1, n1q⟩).slope

lemma restartFourTangentRatePlusFixedAlphaQDifference_eq_scalarCells
    (q a h0 h1 x y0 y1 : ℝ) :
    restartFourTangentRatePlusFixedAlphaQDifferenceArithmetic
        q a h0 h1 x y0 y1 =
      restartFourTangentRateDifferenceQScalarCellsArithmetic
        (restartFourDeltaQuotientArithmetic q h0 h1 0)
        (restartFourDeltaQuotientFixedAlphaQDerivArithmetic q h0 h1 0)
        (restartFourDeltaQuotientArithmetic q h0 h1 1)
        (restartFourDeltaQuotientFixedAlphaQDerivArithmetic q h0 h1 1)
        (restartFourDeltaPlusArithmetic h0 h1 y0)
        (restartFourDeltaPlusFixedAlphaQDerivArithmetic h0 h1 y0)
        (restartFourDeltaPlusArithmetic h0 h1 y1)
        (restartFourDeltaPlusFixedAlphaQDerivArithmetic h0 h1 y1)
        y0 (restartFourPlusRootQDerivArithmetic y0)
        y1 (restartFourPlusRootQDerivArithmetic y1)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x 0)
        (restartFourNumeratorPlusFixedAlphaQDerivArithmetic q a h0 h1 x 0)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x 1)
        (restartFourNumeratorPlusFixedAlphaQDerivArithmetic q a h0 h1 x 1) := by
  simp only [
    restartFourTangentRatePlusFixedAlphaQDifferenceArithmetic,
    restartFourTangentRatePlusDifferenceJet,
    restartFourTangentRateDifferenceQScalarCellsArithmetic,
    restartFourTangentRateDifferenceFromCellsJet,
    restartFourDeltaQuotientFixedAlphaQDerivArithmetic,
    restartFourDeltaPlusFixedAlphaQDerivArithmetic,
    restartFourNumeratorPlusFixedAlphaQDerivArithmetic,
    restartFourDeltaQuotientJet_value,
    restartFourDeltaPlusJet_value,
    restartFourNumeratorPlusJet_value,
    restartFourEndpointLinearJet,
    RestartFourScalarJet.const,
    RestartFourScalarJet.add,
    RestartFourScalarJet.sub,
    RestartFourScalarJet.mul,
    RestartFourScalarJet.div]

end

end ProofProject
