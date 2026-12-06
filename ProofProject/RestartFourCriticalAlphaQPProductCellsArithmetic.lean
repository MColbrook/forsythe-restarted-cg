module

public import ProofProject.RestartFourCriticalAlphaQNumeratorSplitArithmetic

@[expose] public section


/-!
# Primitive cells for the P-kernel endpoint-numerator contribution

The P-kernel contribution is factored at its two reduced-base jets.  This is
the smallest repeated nonlinear boundary in `restartFourPScaledKernelJet`.
-/

namespace ProofProject

noncomputable section

open RestartFourScalarJet

def restartFourPReducedBaseZJet
    (q a h0 h1 z : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dz := restartFourDeltaQuotientJet q h0 h1 z
  restartFourReducedBaseJet da (restartFourPArithmeticJet a)
    dz (restartFourPArithmeticJet z) a z

def restartFourPReducedBaseXJet
    (q a h0 h1 x : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dx := restartFourDeltaPlusJet h0 h1 x
  restartFourReducedBaseJet da (restartFourPArithmeticJet a)
    dx (restartFourPArithmeticJet x) a x

def restartFourPProductFromCellsJet
    (x px pz qz bz bx z : RestartFourScalarJet) :
    RestartFourScalarJet :=
  mul
    (mul (mul (const (-4)) px)
      (sub
        (div (sub (mul bz px) (mul bx pz)) (sub x z))
        (div (mul pz px) (const restartFourC))))
    qz

lemma restartFourNumeratorPProductJet_eq_fromCells
    (q a h0 h1 x z : RestartFourScalarJet) :
    restartFourNumeratorPProductJet q a h0 h1 x z =
      restartFourPProductFromCellsJet x
        (restartFourPArithmeticJet x)
        (restartFourPArithmeticJet z)
        (restartFourQArithmeticJet q z)
        (restartFourPReducedBaseZJet q a h0 h1 z)
        (restartFourPReducedBaseXJet q a h0 h1 x) z := by
  rfl

def restartFourPReducedBaseZFixedAlphaQDerivArithmetic
    (q a h0 h1 z : ℝ) : ℝ :=
  (restartFourPReducedBaseZJet
    ⟨q, 1⟩ ⟨a, 0⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨z, 0⟩).slope

def restartFourPReducedBaseXFixedAlphaQDerivArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  (restartFourPReducedBaseXJet
    ⟨q, 1⟩ ⟨a, 0⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

def restartFourPReducedBaseZValueArithmetic
    (q a h0 h1 z : ℝ) : ℝ :=
  (restartFourPReducedBaseZJet
    ⟨q, 0⟩ ⟨a, 0⟩ ⟨h0, 0⟩ ⟨h1, 0⟩ ⟨z, 0⟩).value

def restartFourPReducedBaseXValueArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  (restartFourPReducedBaseXJet
    ⟨q, 0⟩ ⟨a, 0⟩ ⟨h0, 0⟩ ⟨h1, 0⟩ ⟨x, 0⟩).value

@[simp] lemma restartFourPReducedBaseZJet_value
    (q a h0 h1 z : RestartFourScalarJet) :
    (restartFourPReducedBaseZJet q a h0 h1 z).value =
      restartFourPReducedBaseZValueArithmetic
        q.value a.value h0.value h1.value z.value := by
  rfl

@[simp] lemma restartFourPReducedBaseXJet_value
    (q a h0 h1 x : RestartFourScalarJet) :
    (restartFourPReducedBaseXJet q a h0 h1 x).value =
      restartFourPReducedBaseXValueArithmetic
        q.value a.value h0.value h1.value x.value := by
  rfl

def restartFourPValueFixedAlphaQDerivArithmetic (x : ℝ) : ℝ :=
  (restartFourPArithmeticJet
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

def restartFourQEndpointFixedAlphaQDerivArithmetic (q z : ℝ) : ℝ :=
  (restartFourQArithmeticJet ⟨q, 1⟩ ⟨z, 0⟩).slope

def restartFourPProductQScalarCellsArithmetic
    (x xq px pxq pz qz qzq bz bzq bx bxq z : ℝ) : ℝ :=
  (restartFourPProductFromCellsJet
    ⟨x, xq⟩ ⟨px, pxq⟩ ⟨pz, 0⟩ ⟨qz, qzq⟩
    ⟨bz, bzq⟩ ⟨bx, bxq⟩ ⟨z, 0⟩).slope

lemma restartFourNumeratorPProductFixedAlphaQDeriv_eq_scalarCells
    (q a h0 h1 x z : ℝ) :
    restartFourNumeratorPProductFixedAlphaQDerivArithmetic q a h0 h1 x z =
      restartFourPProductQScalarCellsArithmetic
        x (restartFourPlusRootQDerivArithmetic x)
        (restartFourPArithmeticValue x)
        (restartFourPValueFixedAlphaQDerivArithmetic x)
        (restartFourPArithmeticValue z)
        (restartFourQArithmeticValue q z)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q z)
        (restartFourPReducedBaseZValueArithmetic q a h0 h1 z)
        (restartFourPReducedBaseZFixedAlphaQDerivArithmetic q a h0 h1 z)
        (restartFourPReducedBaseXValueArithmetic q a h0 h1 x)
        (restartFourPReducedBaseXFixedAlphaQDerivArithmetic q a h0 h1 x)
        z := by
  let jq : RestartFourScalarJet := ⟨q, 1⟩
  let ja : RestartFourScalarJet := ⟨a, 0⟩
  let jh0 : RestartFourScalarJet :=
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
  let jh1 : RestartFourScalarJet :=
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
  let jx : RestartFourScalarJet :=
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩
  let jz : RestartFourScalarJet := ⟨z, 0⟩
  have hpx : restartFourPArithmeticJet jx =
      ⟨restartFourPArithmeticValue x,
        restartFourPValueFixedAlphaQDerivArithmetic x⟩ := by
    rfl
  have hpz : restartFourPArithmeticJet jz =
      ⟨restartFourPArithmeticValue z, 0⟩ := by
    simp [jz, restartFourPArithmeticJet, restartFourPArithmeticValue,
      RestartFourScalarJet.const, RestartFourScalarJet.sub,
      RestartFourScalarJet.mul]
  have hqz : restartFourQArithmeticJet jq jz =
      ⟨restartFourQArithmeticValue q z,
        restartFourQEndpointFixedAlphaQDerivArithmetic q z⟩ := by
    rfl
  have hbz : restartFourPReducedBaseZJet jq ja jh0 jh1 jz =
      ⟨restartFourPReducedBaseZValueArithmetic q a h0 h1 z,
        restartFourPReducedBaseZFixedAlphaQDerivArithmetic q a h0 h1 z⟩ := by
    rfl
  have hbx : restartFourPReducedBaseXJet jq ja jh0 jh1 jx =
      ⟨restartFourPReducedBaseXValueArithmetic q a h0 h1 x,
        restartFourPReducedBaseXFixedAlphaQDerivArithmetic q a h0 h1 x⟩ := by
    rfl
  change (restartFourNumeratorPProductJet jq ja jh0 jh1 jx jz).slope = _
  rw [restartFourNumeratorPProductJet_eq_fromCells,
    hpx, hpz, hqz, hbz, hbx]
  rfl

end

end ProofProject
