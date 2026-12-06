module

public import ProofProject.RestartFourSpectralDirectionalDerivatives

@[expose] public section


/-!
# Exact fixed-alpha q derivative of the restart-four critical residual

The scalar first-jet algebra from `RestartFourSpectralDirectionalDerivatives`
is used to differentiate the reduced rational residual while the critical
coordinate is held fixed.  The four moving roots are assigned their exact
inverse-root derivatives from `RestartFourRootDerivatives`.
-/

namespace ProofProject

noncomputable section

open Filter Set
open RestartFourScalarJet

def restartFourPArithmeticJet (z : RestartFourScalarJet) :
    RestartFourScalarJet :=
  mul (mul (mul
    (sub z (const (-3812196375334383 / 1000000000000000 : ℝ)))
    (sub z (const (-3408184613601878 / 10000000000000000 : ℝ))))
    (sub z (const (15054785540322202 / 10000000000000000 : ℝ))))
    (sub z (const (2190808973956946 / 1000000000000000 : ℝ)))

def restartFourQArithmeticJet
    (q z : RestartFourScalarJet) : RestartFourScalarJet :=
  mul (mul (mul
    (sub z q)
    (sub z (const (-23304189906225 / 10000000000000 : ℝ))))
    (sub z (const (6733921795528344 / 10000000000000000 : ℝ))))
    (sub z (const (4323444838404325 / 1000000000000000 : ℝ)))

def restartFourReducedBaseJet
    (da ra dz rz a z : RestartFourScalarJet) : RestartFourScalarJet :=
  div (sub (mul (div da ra) rz) dz)
    (mul (const restartFourC) (sub z a))

def restartFourDeltaQuotientJet
    (q h0 h1 z : RestartFourScalarJet) : RestartFourScalarJet :=
  div
    (sub (mul (restartFourPArithmeticJet z)
      (restartFourQArithmeticJet q z)) (const restartFourC))
    (mul (sub z h0) (sub z h1))

def restartFourDeltaPlusJet
    (h0 h1 x : RestartFourScalarJet) : RestartFourScalarJet :=
  div (const (-2 * restartFourC))
    (mul (sub x h0) (sub x h1))

def restartFourDirectNormalPlusJet
    (q a x : RestartFourScalarJet) : RestartFourScalarJet :=
  let px := restartFourPArithmeticJet x
  mul (div (const 4) (sub x a))
    (add
      (div (mul px px) (restartFourPArithmeticJet a))
      (div (const restartFourC) (restartFourQArithmeticJet q a)))

def restartFourPScaledKernelJet
    (a x z da dx dz : RestartFourScalarJet) : RestartFourScalarJet :=
  let pa := restartFourPArithmeticJet a
  let px := restartFourPArithmeticJet x
  let pz := restartFourPArithmeticJet z
  let bz := restartFourReducedBaseJet da pa dz pz a z
  let bx := restartFourReducedBaseJet da pa dx px a x
  mul (mul (const (-4)) px)
    (sub
      (div (sub (mul bz px) (mul bx pz)) (sub x z))
      (div (mul pz px) (const restartFourC)))

def restartFourQScaledKernelPlusJet
    (q a x z da dx dz : RestartFourScalarJet) : RestartFourScalarJet :=
  let px := restartFourPArithmeticJet x
  let qa := restartFourQArithmeticJet q a
  let qz := restartFourQArithmeticJet q z
  let bz := restartFourReducedBaseJet da qa dz qz a z
  let pxBx := div
    (sub (div (mul (const (-restartFourC)) da) qa) (mul px dx))
    (mul (const restartFourC) (sub x a))
  mul (const 4)
    (add
      (div (sub (mul (const (-restartFourC)) bz) (mul pxBx qz))
        (sub x z))
      qz)

def restartFourNumeratorPlusJet
    (q a h0 h1 x z : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dx := restartFourDeltaPlusJet h0 h1 x
  let dz := restartFourDeltaQuotientJet q h0 h1 z
  sub
    (sub
      (add
        (mul (restartFourPScaledKernelJet a x z da dx dz)
          (restartFourQArithmeticJet q z))
        (mul (restartFourPArithmeticJet z)
          (restartFourQScaledKernelPlusJet q a x z da dx dz)))
      (let px := restartFourPArithmeticJet x
       mul (const 4) (add (mul px px) (const restartFourC))))
    (mul (restartFourDirectNormalPlusJet q a x)
      (div (sub dz da) (sub z a)))

def restartFourResidualReducedJet
    (q a h0 h1 x0 x1 : RestartFourScalarJet) : RestartFourScalarJet :=
  restartFourResidualScalarCellsJet x0 x1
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

def restartFourVCJet (x : RestartFourScalarJet) : RestartFourScalarJet :=
  let px := restartFourPArithmeticJet x
  mul (const 4) (add (mul px px) (const restartFourC))

def restartFourTangentRatePlusJet
    (q a h0 h1 x y dy : RestartFourScalarJet) : RestartFourScalarJet :=
  let d0 := restartFourDeltaQuotientJet q h0 h1 (const 0)
  let d1 := restartFourDeltaQuotientJet q h0 h1 (const 1)
  let v0 := div (restartFourNumeratorPlusJet q a h0 h1 x (const 0)) d0
  let v1 := div (restartFourNumeratorPlusJet q a h0 h1 x (const 1)) d1
  mul (const (-2 / restartFourC))
    (add (mul dy (restartFourEndpointLinearJet v0 v1 y))
      (mul (const 2) (restartFourVCJet x)))

@[simp] lemma restartFourPArithmeticJet_value (z : RestartFourScalarJet) :
    (restartFourPArithmeticJet z).value =
      restartFourPArithmeticValue z.value := by
  rfl

@[simp] lemma restartFourQArithmeticJet_value
    (q z : RestartFourScalarJet) :
    (restartFourQArithmeticJet q z).value =
      restartFourQArithmeticValue q.value z.value := by
  rfl

@[simp] lemma restartFourReducedBaseJet_value
    (da ra dz rz a z : RestartFourScalarJet) :
    (restartFourReducedBaseJet da ra dz rz a z).value =
      restartFourReducedBase da.value ra.value dz.value rz.value
        a.value z.value := by
  rfl

@[simp] lemma restartFourDeltaQuotientJet_value
    (q h0 h1 z : RestartFourScalarJet) :
    (restartFourDeltaQuotientJet q h0 h1 z).value =
      restartFourDeltaQuotientArithmetic q.value h0.value h1.value z.value := by
  rfl

@[simp] lemma restartFourDeltaPlusJet_value
    (h0 h1 x : RestartFourScalarJet) :
    (restartFourDeltaPlusJet h0 h1 x).value =
      restartFourDeltaPlusArithmetic h0.value h1.value x.value := by
  rfl

@[simp] lemma restartFourDirectNormalPlusJet_value
    (q a x : RestartFourScalarJet) :
    (restartFourDirectNormalPlusJet q a x).value =
      restartFourDirectNormalPlusArithmetic q.value a.value x.value := by
  simp only [restartFourDirectNormalPlusJet,
    restartFourDirectNormalPlusArithmetic, restartFourPArithmeticJet_value,
    restartFourQArithmeticJet_value, RestartFourScalarJet.const,
    RestartFourScalarJet.add, RestartFourScalarJet.sub,
    RestartFourScalarJet.mul, RestartFourScalarJet.div, pow_two]

@[simp] lemma restartFourPScaledKernelJet_value
    (a x z da dx dz : RestartFourScalarJet) :
    (restartFourPScaledKernelJet a x z da dx dz).value =
      restartFourPScaledKernelArithmetic a.value x.value z.value
        da.value dx.value dz.value := by
  rfl

@[simp] lemma restartFourQScaledKernelPlusJet_value
    (q a x z da dx dz : RestartFourScalarJet) :
    (restartFourQScaledKernelPlusJet q a x z da dx dz).value =
      restartFourQScaledKernelPlusArithmetic q.value a.value x.value z.value
        da.value dx.value dz.value := by
  rfl

@[simp] lemma restartFourNumeratorPlusJet_value
    (q a h0 h1 x z : RestartFourScalarJet) :
    (restartFourNumeratorPlusJet q a h0 h1 x z).value =
      restartFourNumeratorPlusArithmetic q.value a.value h0.value h1.value
        x.value z.value := by
  simp only [restartFourNumeratorPlusJet,
    restartFourNumeratorPlusArithmetic, restartFourDeltaQuotientJet_value,
    restartFourDeltaPlusJet_value, restartFourPScaledKernelJet_value,
    restartFourQArithmeticJet_value, restartFourPArithmeticJet_value,
    restartFourQScaledKernelPlusJet_value,
    restartFourDirectNormalPlusJet_value, restartFourVCArithmetic,
    RestartFourScalarJet.const, RestartFourScalarJet.add,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul,
    RestartFourScalarJet.div, pow_two]

@[simp] lemma restartFourResidualReducedJet_value
    (q a h0 h1 x0 x1 : RestartFourScalarJet) :
    (restartFourResidualReducedJet q a h0 h1 x0 x1).value =
      restartFourResidualReducedArithmetic q.value a.value h0.value h1.value
        x0.value x1.value := by
  simp only [restartFourResidualReducedJet,
    restartFourResidualScalarCellsJet_value,
    restartFourResidualReducedArithmetic_eq_scalarCells,
    restartFourDeltaQuotientJet_value, restartFourDeltaPlusJet_value,
    restartFourDirectNormalPlusJet_value, restartFourNumeratorPlusJet_value,
    RestartFourScalarJet.const]

@[simp] lemma restartFourVCJet_value (x : RestartFourScalarJet) :
    (restartFourVCJet x).value = restartFourVCArithmetic x.value := by
  simp only [restartFourVCJet, restartFourVCArithmetic,
    restartFourPArithmeticJet_value, RestartFourScalarJet.const,
    RestartFourScalarJet.add, RestartFourScalarJet.mul, pow_two]

@[simp] lemma restartFourTangentRatePlusJet_value
    (q a h0 h1 x y dy : RestartFourScalarJet) :
    (restartFourTangentRatePlusJet q a h0 h1 x y dy).value =
      restartFourTangentRatePlusArithmetic q.value a.value h0.value h1.value
        x.value y.value dy.value := by
  simp only [restartFourTangentRatePlusJet,
    restartFourTangentRatePlusArithmetic,
    restartFourDeltaQuotientJet_value, restartFourNumeratorPlusJet_value,
    restartFourEndpointLinearJet, restartFourVCJet_value,
    RestartFourScalarJet.const, RestartFourScalarJet.add,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul,
    RestartFourScalarJet.div]

def restartFourCriticalResidualFixedAlphaQDerivArithmetic
    (q a h0 h1 x0 x1 : ℝ) : ℝ :=
  (restartFourResidualReducedJet
    ⟨q, 1⟩ ⟨a, 0⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x0, restartFourPlusRootQDerivArithmetic x0⟩
    ⟨x1, restartFourPlusRootQDerivArithmetic x1⟩).slope

def restartFourNumeratorPlusFixedAlphaQDerivArithmetic
    (q a h0 h1 x z : ℝ) : ℝ :=
  (restartFourNumeratorPlusJet
    ⟨q, 1⟩ ⟨a, 0⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩ ⟨z, 0⟩).slope

def restartFourTangentRatePlusFixedAlphaQDerivArithmetic
    (q a h0 h1 x y : ℝ) : ℝ :=
  (restartFourTangentRatePlusJet
    ⟨q, 1⟩ ⟨a, 0⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩
    ⟨y, restartFourPlusRootQDerivArithmetic y⟩
    (restartFourDeltaPlusJet
      ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
      ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
      ⟨y, restartFourPlusRootQDerivArithmetic y⟩)).slope

def restartFourTangentRateQScalarCellsArithmetic
    (d0 d0q d1 d1q dy dyq y yq vc vcq
      n0 n0q n1 n1q : ℝ) : ℝ :=
  let jd0 : RestartFourScalarJet := ⟨d0, d0q⟩
  let jd1 : RestartFourScalarJet := ⟨d1, d1q⟩
  let jdy : RestartFourScalarJet := ⟨dy, dyq⟩
  let jy : RestartFourScalarJet := ⟨y, yq⟩
  let jvc : RestartFourScalarJet := ⟨vc, vcq⟩
  let jn0 : RestartFourScalarJet := ⟨n0, n0q⟩
  let jn1 : RestartFourScalarJet := ⟨n1, n1q⟩
  let v0 := div jn0 jd0
  let v1 := div jn1 jd1
  (mul (const (-2 / restartFourC))
    (add (mul jdy (restartFourEndpointLinearJet v0 v1 jy))
      (mul (const 2) jvc))).slope

def restartFourCriticalResidualQRateCellsArithmetic
    (n0 n1 dn0 dn1 t00 t01 t10 t11 dt00 dt01 dt10 dt11 : ℝ) : ℝ :=
  dn1 * (t00 - t10) + n1 * (dt00 - dt10) -
    dn0 * (t01 - t11) - n0 * (dt01 - dt11)

end

end ProofProject
