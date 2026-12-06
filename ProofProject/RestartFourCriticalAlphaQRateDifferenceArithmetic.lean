module

public import ProofProject.RestartFourCriticalAlphaRateArithmetic

@[expose] public section


/-!
# Shared fixed-alpha q jets for differences of restart-four tangent rates

For fixed tangent node `x`, the two rates with direction nodes `y0` and `y1`
share both endpoint numerators.  Their difference also cancels the `2 * VC(x)`
term exactly.  This module performs those cancellations before numerical
certification.
-/

namespace ProofProject

noncomputable section

open RestartFourScalarJet

def restartFourTangentRateDifferenceFromCellsJet
    (d0 d1 dy0 dy1 y0 y1 n0 n1 : RestartFourScalarJet) :
    RestartFourScalarJet :=
  let v0 := div n0 d0
  let v1 := div n1 d1
  mul (const (-2 / restartFourC))
    (sub
      (mul dy0 (restartFourEndpointLinearJet v0 v1 y0))
      (mul dy1 (restartFourEndpointLinearJet v0 v1 y1)))

private lemma restartFourScalarJet_const_mul_normal_difference
    (k n0 n1 b0 b1 : RestartFourScalarJet) :
    mul k (sub (mul n1 b0) (mul n0 b1)) =
      sub (mul n1 (mul k b0)) (mul n0 (mul k b1)) := by
  cases k
  cases n0
  cases n1
  cases b0
  cases b1
  simp only [RestartFourScalarJet.sub, RestartFourScalarJet.mul]
  congr 1 <;> ring

def restartFourTangentRatePlusDifferenceJet
    (q a h0 h1 x y0 y1 : RestartFourScalarJet) : RestartFourScalarJet :=
  let d0 := restartFourDeltaQuotientJet q h0 h1 (const 0)
  let d1 := restartFourDeltaQuotientJet q h0 h1 (const 1)
  let n0 := restartFourNumeratorPlusJet q a h0 h1 x (const 0)
  let n1 := restartFourNumeratorPlusJet q a h0 h1 x (const 1)
  let dy0 := restartFourDeltaPlusJet h0 h1 y0
  let dy1 := restartFourDeltaPlusJet h0 h1 y1
  restartFourTangentRateDifferenceFromCellsJet
    d0 d1 dy0 dy1 y0 y1 n0 n1

lemma restartFourResidualScalarCellsJet_eq_normal_tangentDifferences
    (x0 x1 d0 d1 dx0 dx1 normal0 normal1
      n00 n01 n10 n11 : RestartFourScalarJet) :
    restartFourResidualScalarCellsJet
        x0 x1 d0 d1 dx0 dx1 normal0 normal1
        n00 n01 n10 n11 =
      sub
        (mul normal1
          (restartFourTangentRateDifferenceFromCellsJet
            d0 d1 dx0 dx1 x0 x1 n00 n01))
        (mul normal0
          (restartFourTangentRateDifferenceFromCellsJet
            d0 d1 dx0 dx1 x0 x1 n10 n11)) := by
  let v00 := div n00 d0
  let v01 := div n01 d1
  let v10 := div n10 d0
  let v11 := div n11 d1
  let b0 := sub
    (mul dx0 (restartFourEndpointLinearJet v00 v01 x0))
    (mul dx1 (restartFourEndpointLinearJet v00 v01 x1))
  let b1 := sub
    (mul dx0 (restartFourEndpointLinearJet v10 v11 x0))
    (mul dx1 (restartFourEndpointLinearJet v10 v11 x1))
  simpa only [restartFourResidualScalarCellsJet,
    restartFourTangentRateDifferenceFromCellsJet,
    v00, v01, v10, v11, b0, b1] using
    (restartFourScalarJet_const_mul_normal_difference
      (const (-2 / restartFourC)) normal0 normal1 b0 b1)

lemma restartFourResidualReducedJet_eq_normal_tangentDifferences
    (q a h0 h1 x0 x1 : RestartFourScalarJet) :
    restartFourResidualReducedJet q a h0 h1 x0 x1 =
      sub
        (mul (restartFourDirectNormalPlusJet q a x1)
          (restartFourTangentRatePlusDifferenceJet
            q a h0 h1 x0 x0 x1))
        (mul (restartFourDirectNormalPlusJet q a x0)
          (restartFourTangentRatePlusDifferenceJet
            q a h0 h1 x1 x0 x1)) := by
  exact restartFourResidualScalarCellsJet_eq_normal_tangentDifferences
    x0 x1
    (restartFourDeltaQuotientJet q h0 h1 (const 0))
    (restartFourDeltaQuotientJet q h0 h1 (const 1))
    (restartFourDeltaPlusJet h0 h1 x0)
    (restartFourDeltaPlusJet h0 h1 x1)
    (restartFourDirectNormalPlusJet q a x0)
    (restartFourDirectNormalPlusJet q a x1)
    (restartFourNumeratorPlusJet q a h0 h1 x0 (const 0))
    (restartFourNumeratorPlusJet q a h0 h1 x0 (const 1))
    (restartFourNumeratorPlusJet q a h0 h1 x1 (const 0))
    (restartFourNumeratorPlusJet q a h0 h1 x1 (const 1))

@[simp] lemma restartFourTangentRatePlusDifferenceJet_value
    (q a h0 h1 x y0 y1 : RestartFourScalarJet) :
    (restartFourTangentRatePlusDifferenceJet q a h0 h1 x y0 y1).value =
      restartFourTangentRatePlusArithmetic q.value a.value
          h0.value h1.value x.value y0.value
          (restartFourDeltaPlusArithmetic h0.value h1.value y0.value) -
        restartFourTangentRatePlusArithmetic q.value a.value
          h0.value h1.value x.value y1.value
          (restartFourDeltaPlusArithmetic h0.value h1.value y1.value) := by
  simp only [restartFourTangentRatePlusDifferenceJet,
    restartFourTangentRateDifferenceFromCellsJet,
    restartFourTangentRatePlusArithmetic,
    restartFourDeltaQuotientJet_value, restartFourDeltaPlusJet_value,
    restartFourNumeratorPlusJet_value, restartFourEndpointLinearJet,
    RestartFourScalarJet.const, RestartFourScalarJet.add,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul,
    RestartFourScalarJet.div]
  ring

def restartFourTangentRatePlusFixedAlphaQDifferenceArithmetic
    (q a h0 h1 x y0 y1 : ℝ) : ℝ :=
  (restartFourTangentRatePlusDifferenceJet
    ⟨q, 1⟩ ⟨a, 0⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩
    ⟨y0, restartFourPlusRootQDerivArithmetic y0⟩
    ⟨y1, restartFourPlusRootQDerivArithmetic y1⟩).slope

def restartFourCriticalResidualQDifferenceCellsArithmetic
    (n0 n1 dn0 dn1 tdiff0 tdiff1 dtdiff0 dtdiff1 : ℝ) : ℝ :=
  (sub
    (mul ⟨n1, dn1⟩ ⟨tdiff0, dtdiff0⟩)
    (mul ⟨n0, dn0⟩ ⟨tdiff1, dtdiff1⟩)).slope

end


end ProofProject
