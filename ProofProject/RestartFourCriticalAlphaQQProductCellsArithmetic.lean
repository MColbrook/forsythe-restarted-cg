module

public import ProofProject.RestartFourCriticalAlphaQPProduct01

@[expose] public section


/-!
# Primitive cells for the Q-kernel endpoint-numerator contribution

The Q-kernel contribution is split at its Q-based reduced endpoint and its
`pxBx` quotient.  Both values are reused inside the final small scalar jet.
-/

namespace ProofProject

noncomputable section

open RestartFourScalarJet

def restartFourQReducedBaseZJet
    (q a h0 h1 z : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dz := restartFourDeltaQuotientJet q h0 h1 z
  restartFourReducedBaseJet da (restartFourQArithmeticJet q a)
    dz (restartFourQArithmeticJet q z) a z

def restartFourQPxBxJet
    (q a h0 h1 x : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dx := restartFourDeltaPlusJet h0 h1 x
  let px := restartFourPArithmeticJet x
  let qa := restartFourQArithmeticJet q a
  div
    (sub (div (mul (const (-restartFourC)) da) qa) (mul px dx))
    (mul (const restartFourC) (sub x a))

def restartFourQScaledKernelFromCellsJet
    (x z qz bz pxBx : RestartFourScalarJet) : RestartFourScalarJet :=
  mul (const 4)
    (add
      (div (sub (mul (const (-restartFourC)) bz) (mul pxBx qz))
        (sub x z))
      qz)

def restartFourQProductFromCellsJet
    (pz x z qz bz pxBx : RestartFourScalarJet) : RestartFourScalarJet :=
  mul pz (restartFourQScaledKernelFromCellsJet x z qz bz pxBx)

lemma restartFourNumeratorQProductJet_eq_fromCells
    (q a h0 h1 x z : RestartFourScalarJet) :
    restartFourNumeratorQProductJet q a h0 h1 x z =
      restartFourQProductFromCellsJet
        (restartFourPArithmeticJet z) x z
        (restartFourQArithmeticJet q z)
        (restartFourQReducedBaseZJet q a h0 h1 z)
        (restartFourQPxBxJet q a h0 h1 x) := by
  rfl

def restartFourQReducedBaseZFixedAlphaQDerivArithmetic
    (q a h0 h1 z : ℝ) : ℝ :=
  (restartFourQReducedBaseZJet
    ⟨q, 1⟩ ⟨a, 0⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨z, 0⟩).slope

def restartFourQPxBxFixedAlphaQDerivArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  (restartFourQPxBxJet
    ⟨q, 1⟩ ⟨a, 0⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

def restartFourQReducedBaseZValueArithmetic
    (q a h0 h1 z : ℝ) : ℝ :=
  (restartFourQReducedBaseZJet
    ⟨q, 0⟩ ⟨a, 0⟩ ⟨h0, 0⟩ ⟨h1, 0⟩ ⟨z, 0⟩).value

def restartFourQPxBxValueArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  (restartFourQPxBxJet
    ⟨q, 0⟩ ⟨a, 0⟩ ⟨h0, 0⟩ ⟨h1, 0⟩ ⟨x, 0⟩).value

@[simp] lemma restartFourQReducedBaseZJet_value
    (q a h0 h1 z : RestartFourScalarJet) :
    (restartFourQReducedBaseZJet q a h0 h1 z).value =
      restartFourQReducedBaseZValueArithmetic
        q.value a.value h0.value h1.value z.value := by
  rfl

@[simp] lemma restartFourQPxBxJet_value
    (q a h0 h1 x : RestartFourScalarJet) :
    (restartFourQPxBxJet q a h0 h1 x).value =
      restartFourQPxBxValueArithmetic
        q.value a.value h0.value h1.value x.value := by
  rfl

def restartFourQProductQScalarCellsArithmetic
    (pz x xq z qz qzq bz bzq pxBx pxBxq : ℝ) : ℝ :=
  (restartFourQProductFromCellsJet
    ⟨pz, 0⟩ ⟨x, xq⟩ ⟨z, 0⟩ ⟨qz, qzq⟩
    ⟨bz, bzq⟩ ⟨pxBx, pxBxq⟩).slope

lemma restartFourNumeratorQProductFixedAlphaQDeriv_eq_scalarCells
    (q a h0 h1 x z : ℝ) :
    restartFourNumeratorQProductFixedAlphaQDerivArithmetic q a h0 h1 x z =
      restartFourQProductQScalarCellsArithmetic
        (restartFourPArithmeticValue z)
        x (restartFourPlusRootQDerivArithmetic x) z
        (restartFourQArithmeticValue q z)
        (restartFourQEndpointFixedAlphaQDerivArithmetic q z)
        (restartFourQReducedBaseZValueArithmetic q a h0 h1 z)
        (restartFourQReducedBaseZFixedAlphaQDerivArithmetic q a h0 h1 z)
        (restartFourQPxBxValueArithmetic q a h0 h1 x)
        (restartFourQPxBxFixedAlphaQDerivArithmetic q a h0 h1 x) := by
  let jq : RestartFourScalarJet := ⟨q, 1⟩
  let ja : RestartFourScalarJet := ⟨a, 0⟩
  let jh0 : RestartFourScalarJet :=
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
  let jh1 : RestartFourScalarJet :=
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
  let jx : RestartFourScalarJet :=
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩
  let jz : RestartFourScalarJet := ⟨z, 0⟩
  have hpz : restartFourPArithmeticJet jz =
      ⟨restartFourPArithmeticValue z, 0⟩ := by
    simp [jz, restartFourPArithmeticJet, restartFourPArithmeticValue,
      RestartFourScalarJet.const, RestartFourScalarJet.sub,
      RestartFourScalarJet.mul]
  have hqz : restartFourQArithmeticJet jq jz =
      ⟨restartFourQArithmeticValue q z,
        restartFourQEndpointFixedAlphaQDerivArithmetic q z⟩ := by
    rfl
  have hbz : restartFourQReducedBaseZJet jq ja jh0 jh1 jz =
      ⟨restartFourQReducedBaseZValueArithmetic q a h0 h1 z,
        restartFourQReducedBaseZFixedAlphaQDerivArithmetic q a h0 h1 z⟩ := by
    rfl
  have hpxBx : restartFourQPxBxJet jq ja jh0 jh1 jx =
      ⟨restartFourQPxBxValueArithmetic q a h0 h1 x,
        restartFourQPxBxFixedAlphaQDerivArithmetic q a h0 h1 x⟩ := by
    rfl
  change (restartFourNumeratorQProductJet jq ja jh0 jh1 jx jz).slope = _
  rw [restartFourNumeratorQProductJet_eq_fromCells,
    hpz, hqz, hbz, hpxBx]
  rfl

end

end ProofProject
