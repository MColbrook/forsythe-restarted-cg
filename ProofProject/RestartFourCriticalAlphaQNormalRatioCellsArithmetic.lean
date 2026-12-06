module

public import ProofProject.RestartFourCriticalAlphaQVC01
public import ProofProject.RestartFourCriticalAlphaQNormalCells

@[expose] public section


/-!
# Scalar cells for the normal-ratio endpoint-numerator contribution
-/

namespace ProofProject

noncomputable section

open RestartFourScalarJet

def restartFourDeltaDifferenceRatioJet
    (q a h0 h1 z : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dz := restartFourDeltaQuotientJet q h0 h1 z
  div (sub dz da) (sub z a)

def restartFourDeltaDifferenceRatioValueArithmetic
    (q a h0 h1 z : ℝ) : ℝ :=
  (restartFourDeltaDifferenceRatioJet
    ⟨q, 0⟩ ⟨a, 0⟩ ⟨h0, 0⟩ ⟨h1, 0⟩ ⟨z, 0⟩).value

def restartFourDeltaDifferenceRatioFixedAlphaQDerivArithmetic
    (q a h0 h1 z : ℝ) : ℝ :=
  (restartFourDeltaDifferenceRatioJet
    ⟨q, 1⟩ ⟨a, 0⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨z, 0⟩).slope

def restartFourNormalRatioProductQScalarCellsArithmetic
    (normal normalq ratio ratioq : ℝ) : ℝ :=
  (mul ⟨normal, normalq⟩ ⟨ratio, ratioq⟩).slope

lemma restartFourNumeratorNormalRatioProductFixedAlphaQDeriv_eq_scalarCells
    (q a h0 h1 x z : ℝ) :
    restartFourNumeratorNormalRatioProductFixedAlphaQDerivArithmetic
        q a h0 h1 x z =
      restartFourNormalRatioProductQScalarCellsArithmetic
        (restartFourDirectNormalPlusArithmetic q a x)
        (restartFourDirectNormalPlusFixedAlphaQDerivArithmetic q a x)
        (restartFourDeltaDifferenceRatioValueArithmetic q a h0 h1 z)
        (restartFourDeltaDifferenceRatioFixedAlphaQDerivArithmetic
          q a h0 h1 z) := by
  simp only [
    restartFourNumeratorNormalRatioProductFixedAlphaQDerivArithmetic,
    restartFourNumeratorNormalRatioProductJet,
    restartFourNormalRatioProductQScalarCellsArithmetic,
    restartFourDirectNormalPlusFixedAlphaQDerivArithmetic,
    restartFourDeltaDifferenceRatioValueArithmetic,
    restartFourDeltaDifferenceRatioFixedAlphaQDerivArithmetic,
    restartFourDeltaDifferenceRatioJet,
    RestartFourScalarJet.mul,
    RestartFourScalarJet.sub,
    RestartFourScalarJet.div,
    restartFourDeltaQuotientJet_value,
    restartFourDirectNormalPlusJet_value]

end

end ProofProject
