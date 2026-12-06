module

public import ProofProject.RestartFourCriticalAlphaRateArithmetic

@[expose] public section


/-!
# Additive cells for fixed-alpha q derivatives of endpoint numerators

The four definitions below are the exact additive/product boundaries in
`restartFourNumeratorPlusJet`.  They permit the expensive endpoint-numerator
kernel checks to be replayed as several smaller proof terms.
-/

namespace ProofProject

noncomputable section

open RestartFourScalarJet

def restartFourNumeratorPProductJet
    (q a h0 h1 x z : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dx := restartFourDeltaPlusJet h0 h1 x
  let dz := restartFourDeltaQuotientJet q h0 h1 z
  mul (restartFourPScaledKernelJet a x z da dx dz)
    (restartFourQArithmeticJet q z)

def restartFourNumeratorQProductJet
    (q a h0 h1 x z : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dx := restartFourDeltaPlusJet h0 h1 x
  let dz := restartFourDeltaQuotientJet q h0 h1 z
  mul (restartFourPArithmeticJet z)
    (restartFourQScaledKernelPlusJet q a x z da dx dz)

def restartFourNumeratorNormalRatioProductJet
    (q a h0 h1 x z : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dz := restartFourDeltaQuotientJet q h0 h1 z
  mul (restartFourDirectNormalPlusJet q a x)
    (div (sub dz da) (sub z a))

def restartFourNumeratorVCJet (x : RestartFourScalarJet) :
    RestartFourScalarJet :=
  restartFourVCJet x

lemma restartFourNumeratorPlusJet_eq_additiveCells
    (q a h0 h1 x z : RestartFourScalarJet) :
    restartFourNumeratorPlusJet q a h0 h1 x z =
      sub
        (sub
          (add
            (restartFourNumeratorPProductJet q a h0 h1 x z)
            (restartFourNumeratorQProductJet q a h0 h1 x z))
          (restartFourNumeratorVCJet x))
        (restartFourNumeratorNormalRatioProductJet q a h0 h1 x z) := by
  rfl

def restartFourNumeratorPProductFixedAlphaQDerivArithmetic
    (q a h0 h1 x z : ℝ) : ℝ :=
  (restartFourNumeratorPProductJet
    ⟨q, 1⟩ ⟨a, 0⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩ ⟨z, 0⟩).slope

def restartFourNumeratorQProductFixedAlphaQDerivArithmetic
    (q a h0 h1 x z : ℝ) : ℝ :=
  (restartFourNumeratorQProductJet
    ⟨q, 1⟩ ⟨a, 0⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩ ⟨z, 0⟩).slope

def restartFourNumeratorNormalRatioProductFixedAlphaQDerivArithmetic
    (q a h0 h1 x z : ℝ) : ℝ :=
  (restartFourNumeratorNormalRatioProductJet
    ⟨q, 1⟩ ⟨a, 0⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩ ⟨z, 0⟩).slope

def restartFourNumeratorVCFixedAlphaQDerivArithmetic (x : ℝ) : ℝ :=
  (restartFourNumeratorVCJet
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

def restartFourNumeratorQAdditiveCellsArithmetic
    (pTerm qTerm vcTerm normalRatioTerm : ℝ) : ℝ :=
  pTerm + qTerm - vcTerm - normalRatioTerm

lemma restartFourNumeratorPlusFixedAlphaQDeriv_eq_additiveCells
    (q a h0 h1 x z : ℝ) :
    restartFourNumeratorPlusFixedAlphaQDerivArithmetic q a h0 h1 x z =
      restartFourNumeratorQAdditiveCellsArithmetic
        (restartFourNumeratorPProductFixedAlphaQDerivArithmetic
          q a h0 h1 x z)
        (restartFourNumeratorQProductFixedAlphaQDerivArithmetic
          q a h0 h1 x z)
        (restartFourNumeratorVCFixedAlphaQDerivArithmetic x)
        (restartFourNumeratorNormalRatioProductFixedAlphaQDerivArithmetic
          q a h0 h1 x z) := by
  have h := congrArg RestartFourScalarJet.slope
    (restartFourNumeratorPlusJet_eq_additiveCells
      ⟨q, 1⟩ ⟨a, 0⟩
      ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
      ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
      ⟨x, restartFourPlusRootQDerivArithmetic x⟩ ⟨z, 0⟩)
  simpa only [restartFourNumeratorPlusFixedAlphaQDerivArithmetic,
    restartFourNumeratorPProductFixedAlphaQDerivArithmetic,
    restartFourNumeratorQProductFixedAlphaQDerivArithmetic,
    restartFourNumeratorVCFixedAlphaQDerivArithmetic,
    restartFourNumeratorNormalRatioProductFixedAlphaQDerivArithmetic,
    restartFourNumeratorQAdditiveCellsArithmetic,
    RestartFourScalarJet.add, RestartFourScalarJet.sub] using h

end

end ProofProject
