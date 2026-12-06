module

public import ProofProject.RestartFourSpectralAlphaSlopeKernelQDiagonal1

@[expose] public section


/-!
# Scalar-jet assembly of tangent-alpha total slopes

The costly second derivatives of the P/Q reduced kernels enter as two opaque
jets.  Everything remaining is the small diagonal/off-diagonal rate formula.
-/

namespace ProofProject

noncomputable section

open RestartFourScalarJet

def restartFourTangentRateDiagonalAlphaScalarCellJet
    (px rq drq normal dnormal dkp dkq : RestartFourScalarJet) :
    RestartFourScalarJet :=
  mul (const (-2 / restartFourC))
    (sub
      (add (mul (const (4 * restartFourC)) dkp)
        (mul (mul (const 4) (mul px px)) dkq))
      (add (mul dnormal rq) (mul normal drq)))

def restartFourTangentRateOffDiagonalAlphaScalarCellJet
    (px py rq drq normal dnormal dkp dkq : RestartFourScalarJet) :
    RestartFourScalarJet :=
  mul (const (-2 / restartFourC))
    (sub
      (mul (mul (const 4) px)
        (add (div (mul (const restartFourC) dkp) py)
          (mul py dkq)))
      (add (mul dnormal rq) (mul normal drq)))

@[simp] theorem restartFourTangentRateDiagonalAlphaScalarCellJet_value
    (px rq drq normal dnormal dkp dkq : RestartFourScalarJet) :
    (restartFourTangentRateDiagonalAlphaScalarCellJet
      px rq drq normal dnormal dkp dkq).value =
      restartFourTangentRateDiagonalAlphaScalarCellsArithmetic
        px.value rq.value drq.value normal.value dnormal.value
        dkp.value dkq.value := by
  simp only [restartFourTangentRateDiagonalAlphaScalarCellJet,
    restartFourTangentRateDiagonalAlphaScalarCellsArithmetic,
    RestartFourScalarJet.const, RestartFourScalarJet.add,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul, pow_two]

@[simp] theorem restartFourTangentRateOffDiagonalAlphaScalarCellJet_value
    (px py rq drq normal dnormal dkp dkq : RestartFourScalarJet) :
    (restartFourTangentRateOffDiagonalAlphaScalarCellJet
      px py rq drq normal dnormal dkp dkq).value =
      restartFourTangentRateOffDiagonalAlphaScalarCellsArithmetic
        px.value py.value rq.value drq.value normal.value dnormal.value
        dkp.value dkq.value := by
  simp only [restartFourTangentRateOffDiagonalAlphaScalarCellJet,
    restartFourTangentRateOffDiagonalAlphaScalarCellsArithmetic,
    RestartFourScalarJet.const, RestartFourScalarJet.add,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul,
    RestartFourScalarJet.div]

def restartFourDeltaRatioAlphaBranchJet
    (q a h0 h1 x : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dx := restartFourDeltaPlusJet h0 h1 x
  div (sub dx da) (sub x a)

def restartFourDeltaRatioAlphaDerivBranchJet
    (q a h0 h1 x : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dda := restartFourDeltaQuotientAlphaDerivJet q h0 h1 a
  let dx := restartFourDeltaPlusJet h0 h1 x
  let xa := sub x a
  div (add (mul (neg dda) xa) (sub dx da)) (mul xa xa)

def restartFourTangentRateDiagonalAlphaBranchCellJet
    (q a h0 h1 x dkp dkq : RestartFourScalarJet) :
    RestartFourScalarJet :=
  restartFourTangentRateDiagonalAlphaScalarCellJet
    (restartFourPArithmeticJet x)
    (restartFourDeltaRatioAlphaBranchJet q a h0 h1 x)
    (restartFourDeltaRatioAlphaDerivBranchJet q a h0 h1 x)
    (restartFourDirectNormalPlusJet q a x)
    (restartFourDirectNormalPlusAlphaDerivJet q a x) dkp dkq

def restartFourTangentRateOffDiagonalAlphaBranchCellJet
    (q a h0 h1 x y dkp dkq : RestartFourScalarJet) :
    RestartFourScalarJet :=
  restartFourTangentRateOffDiagonalAlphaScalarCellJet
    (restartFourPArithmeticJet x) (restartFourPArithmeticJet y)
    (restartFourDeltaRatioAlphaBranchJet q a h0 h1 y)
    (restartFourDeltaRatioAlphaDerivBranchJet q a h0 h1 y)
    (restartFourDirectNormalPlusJet q a x)
    (restartFourDirectNormalPlusAlphaDerivJet q a x) dkp dkq

def restartFourPValueAlphaBranchSlopeArithmetic (x : ℝ) : ℝ :=
  (restartFourPArithmeticJet
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

def restartFourDeltaRatioAlphaBranchSlopeArithmetic
    (q a alphaSlope h0 h1 x : ℝ) : ℝ :=
  (restartFourDeltaRatioAlphaBranchJet
    ⟨q, 1⟩ ⟨a, alphaSlope⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

def restartFourDeltaRatioAlphaDerivBranchSlopeArithmetic
    (q a alphaSlope h0 h1 x : ℝ) : ℝ :=
  (restartFourDeltaRatioAlphaDerivBranchJet
    ⟨q, 1⟩ ⟨a, alphaSlope⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

def restartFourTangentRateDiagonalAlphaBranchCellSlopeArithmetic
    (q a alphaSlope h0 h1 x dkp dkpSlope dkq dkqSlope : ℝ) : ℝ :=
  (restartFourTangentRateDiagonalAlphaBranchCellJet
    ⟨q, 1⟩ ⟨a, alphaSlope⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩
    ⟨dkp, dkpSlope⟩ ⟨dkq, dkqSlope⟩).slope

def restartFourTangentRateOffDiagonalAlphaBranchCellSlopeArithmetic
    (q a alphaSlope h0 h1 x y dkp dkpSlope dkq dkqSlope : ℝ) : ℝ :=
  (restartFourTangentRateOffDiagonalAlphaBranchCellJet
    ⟨q, 1⟩ ⟨a, alphaSlope⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩
    ⟨y, restartFourPlusRootQDerivArithmetic y⟩
    ⟨dkp, dkpSlope⟩ ⟨dkq, dkqSlope⟩).slope

end


end ProofProject
