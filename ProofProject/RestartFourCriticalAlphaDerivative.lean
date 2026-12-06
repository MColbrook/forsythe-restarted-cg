module

public import ProofProject.RestartFourCriticalResidualTransfer

@[expose] public section


/-!
# Exact alpha derivative of the reduced restart-four residual

The numerical certificate is kept separate from this exact first-jet
calculation.  All roots and `q` are fixed; only the critical coordinate `a`
is differentiated.
-/

namespace ProofProject

noncomputable section

open Set

def restartFourPArithmeticDeriv (a : ℝ) : ℝ :=
  let f0 := a - (-3812196375334383 / 1000000000000000 : ℝ)
  let f1 := a - (-3408184613601878 / 10000000000000000 : ℝ)
  let f2 := a - (15054785540322202 / 10000000000000000 : ℝ)
  let f3 := a - (2190808973956946 / 1000000000000000 : ℝ)
  ((f1 + f0) * f2 + f0 * f1) * f3 + f0 * f1 * f2

def restartFourQArithmeticDeriv (q a : ℝ) : ℝ :=
  let f0 := a - q
  let f1 := a - (-23304189906225 / 10000000000000 : ℝ)
  let f2 := a - (6733921795528344 / 10000000000000000 : ℝ)
  let f3 := a - (4323444838404325 / 1000000000000000 : ℝ)
  ((f1 + f0) * f2 + f0 * f1) * f3 + f0 * f1 * f2

lemma restartFourPArithmeticValue_hasDerivAt (a : ℝ) :
    HasDerivAt restartFourPArithmeticValue
      (restartFourPArithmeticDeriv a) a := by
  have h0 : HasDerivAt
      (fun t : ℝ ↦ t - (-3812196375334383 / 1000000000000000 : ℝ)) 1 a :=
    (hasDerivAt_id a).sub_const _
  have h1 : HasDerivAt
      (fun t : ℝ ↦ t - (-3408184613601878 / 10000000000000000 : ℝ)) 1 a :=
    (hasDerivAt_id a).sub_const _
  have h2 : HasDerivAt
      (fun t : ℝ ↦ t - (15054785540322202 / 10000000000000000 : ℝ)) 1 a :=
    (hasDerivAt_id a).sub_const _
  have h3 : HasDerivAt
      (fun t : ℝ ↦ t - (2190808973956946 / 1000000000000000 : ℝ)) 1 a :=
    (hasDerivAt_id a).sub_const _
  have h := (((h0.mul h1).mul h2).mul h3)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    rfl
  · simp only [restartFourPArithmeticDeriv, Pi.mul_apply, one_mul, mul_one]

lemma restartFourQArithmeticValue_hasDerivAt (q a : ℝ) :
    HasDerivAt (restartFourQArithmeticValue q)
      (restartFourQArithmeticDeriv q a) a := by
  have h0 : HasDerivAt (fun t : ℝ ↦ t - q) 1 a :=
    (hasDerivAt_id a).sub_const _
  have h1 : HasDerivAt
      (fun t : ℝ ↦ t - (-23304189906225 / 10000000000000 : ℝ)) 1 a :=
    (hasDerivAt_id a).sub_const _
  have h2 : HasDerivAt
      (fun t : ℝ ↦ t - (6733921795528344 / 10000000000000000 : ℝ)) 1 a :=
    (hasDerivAt_id a).sub_const _
  have h3 : HasDerivAt
      (fun t : ℝ ↦ t - (4323444838404325 / 1000000000000000 : ℝ)) 1 a :=
    (hasDerivAt_id a).sub_const _
  have h := (((h0.mul h1).mul h2).mul h3)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    rfl
  · simp only [restartFourQArithmeticDeriv, Pi.mul_apply, one_mul, mul_one]

def restartFourDeltaQuotientAlphaDeriv
    (q h0 h1 a : ℝ) : ℝ :=
  let p := restartFourPArithmeticValue a
  let dp := restartFourPArithmeticDeriv a
  let qa := restartFourQArithmeticValue q a
  let dqa := restartFourQArithmeticDeriv q a
  let num := p * qa - restartFourC
  let dnum := dp * qa + p * dqa
  let den := (a - h0) * (a - h1)
  let dden := (a - h1) + (a - h0)
  (dnum * den - num * dden) / den ^ 2

lemma restartFourDeltaQuotientArithmetic_hasDerivAt
    {q h0 h1 a : ℝ} (hden : (a - h0) * (a - h1) ≠ 0) :
    HasDerivAt (fun t ↦ restartFourDeltaQuotientArithmetic q h0 h1 t)
      (restartFourDeltaQuotientAlphaDeriv q h0 h1 a) a := by
  have hp := restartFourPArithmeticValue_hasDerivAt a
  have hq := restartFourQArithmeticValue_hasDerivAt q a
  have hnum := (hp.mul hq).sub_const restartFourC
  have hden0 : HasDerivAt (fun t : ℝ ↦ (t - h0) * (t - h1))
      ((a - h1) + (a - h0)) a := by
    have h := ((hasDerivAt_id a).sub_const h0).mul
      ((hasDerivAt_id a).sub_const h1)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [] with t
      rfl
    · simp
  have hdiv := hnum.div hden0 hden
  refine (hdiv.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    rfl
  · rfl

def restartFourReducedBaseAlphaDeriv
    (da dda ra dra dz rz a z : ℝ) : ℝ :=
  let u := da / ra * rz - dz
  let du := ((dda * ra - da * dra) / ra ^ 2) * rz
  let v := restartFourC * (z - a)
  let dv := -restartFourC
  (du * v - u * dv) / v ^ 2

lemma restartFourReducedBase_comp_hasDerivAt
    {Da Ra : ℝ → ℝ} {da dda ra dra dz rz a z : ℝ}
    (hDa : HasDerivAt Da dda a) (hDaValue : Da a = da)
    (hRa : HasDerivAt Ra dra a) (hRaValue : Ra a = ra)
    (hra : ra ≠ 0) (hza : z ≠ a) :
    HasDerivAt
      (fun t ↦ restartFourReducedBase (Da t) (Ra t) dz rz t z)
      (restartFourReducedBaseAlphaDeriv da dda ra dra dz rz a z) a := by
  have hquot := hDa.div hRa (hRaValue.trans_ne hra)
  have hu := (hquot.mul_const rz).sub_const dz
  have hzsub : HasDerivAt (fun t : ℝ ↦ z - t) (-1) a := by
    have h := (hasDerivAt_const (x := a) z).sub (hasDerivAt_id a)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [] with t
      rfl
    · simp
  have hv : HasDerivAt (fun t : ℝ ↦ restartFourC * (z - t))
      (-restartFourC) a := by
    simpa using hzsub.const_mul restartFourC
  have hvne : restartFourC * (z - a) ≠ 0 :=
    mul_ne_zero (by norm_num [restartFourC]) (sub_ne_zero.mpr hza)
  have h := hu.div hv hvne
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    rfl
  · simp only [restartFourReducedBaseAlphaDeriv, Pi.div_apply,
      hDaValue, hRaValue]

def restartFourDirectNormalPlusAlphaDeriv (q a x : ℝ) : ℝ :=
  let pa := restartFourPArithmeticValue a
  let dpa := restartFourPArithmeticDeriv a
  let qa := restartFourQArithmeticValue q a
  let dqa := restartFourQArithmeticDeriv q a
  let px := restartFourPArithmeticValue x
  let b := px ^ 2 / pa + restartFourC / qa
  let db := -(px ^ 2 * dpa / pa ^ 2) -
    restartFourC * dqa / qa ^ 2
  4 / (x - a) ^ 2 * b + 4 / (x - a) * db

lemma restartFourDirectNormalPlusArithmetic_hasDerivAt
    {q a x : ℝ}
    (hpa : restartFourPArithmeticValue a ≠ 0)
    (hqa : restartFourQArithmeticValue q a ≠ 0)
    (hxa : x ≠ a) :
    HasDerivAt (fun t ↦ restartFourDirectNormalPlusArithmetic q t x)
      (restartFourDirectNormalPlusAlphaDeriv q a x) a := by
  let px := restartFourPArithmeticValue x
  have hp := restartFourPArithmeticValue_hasDerivAt a
  have hq := restartFourQArithmeticValue_hasDerivAt q a
  have hbp := (hasDerivAt_const (x := a) (px ^ 2)).div hp hpa
  have hbq := (hasDerivAt_const (x := a) restartFourC).div hq hqa
  have hb := hbp.add hbq
  have hden : HasDerivAt (fun t : ℝ ↦ x - t) (-1) a := by
    have h := (hasDerivAt_const (x := a) x).sub (hasDerivAt_id a)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [] with t
      rfl
    · simp
  have hpref := (hasDerivAt_const (x := a) (4 : ℝ)).div hden
    (sub_ne_zero.mpr hxa)
  have h := hpref.mul hb
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    rfl
  · simp only [restartFourDirectNormalPlusAlphaDeriv]
    dsimp [px]
    ring

def restartFourPScaledKernelAlphaDeriv
    (a x z da dda dx dz : ℝ) : ℝ :=
  let pa := restartFourPArithmeticValue a
  let dpa := restartFourPArithmeticDeriv a
  let px := restartFourPArithmeticValue x
  let pz := restartFourPArithmeticValue z
  let dbz := restartFourReducedBaseAlphaDeriv
    da dda pa dpa dz pz a z
  let dbx := restartFourReducedBaseAlphaDeriv
    da dda pa dpa dx px a x
  (-4 : ℝ) * px * ((dbz * px - dbx * pz) / (x - z))

def restartFourQScaledKernelPlusAlphaDeriv
    (q a x z da dda dx dz : ℝ) : ℝ :=
  let px := restartFourPArithmeticValue x
  let qa := restartFourQArithmeticValue q a
  let dqa := restartFourQArithmeticDeriv q a
  let qz := restartFourQArithmeticValue q z
  let dbz := restartFourReducedBaseAlphaDeriv
    da dda qa dqa dz qz a z
  let u := -restartFourC * da / qa - px * dx
  let du := -restartFourC * ((dda * qa - da * dqa) / qa ^ 2)
  let v := restartFourC * (x - a)
  let dv := -restartFourC
  let dpxBx := (du * v - u * dv) / v ^ 2
  4 * ((-restartFourC * dbz - dpxBx * qz) / (x - z))

lemma restartFourPScaledKernelArithmetic_hasDerivAt
    {q a h0 h1 x z : ℝ}
    (hden : (a - h0) * (a - h1) ≠ 0)
    (hpa : restartFourPArithmeticValue a ≠ 0)
    (hxa : x ≠ a) (hza : z ≠ a) :
    HasDerivAt
      (fun t ↦ restartFourPScaledKernelArithmetic t x z
        (restartFourDeltaQuotientArithmetic q h0 h1 t)
        (restartFourDeltaPlusArithmetic h0 h1 x)
        (restartFourDeltaQuotientArithmetic q h0 h1 z))
      (restartFourPScaledKernelAlphaDeriv a x z
        (restartFourDeltaQuotientArithmetic q h0 h1 a)
        (restartFourDeltaQuotientAlphaDeriv q h0 h1 a)
        (restartFourDeltaPlusArithmetic h0 h1 x)
        (restartFourDeltaQuotientArithmetic q h0 h1 z)) a := by
  let Da := fun t : ℝ ↦ restartFourDeltaQuotientArithmetic q h0 h1 t
  let da := Da a
  let dda := restartFourDeltaQuotientAlphaDeriv q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let dz := restartFourDeltaQuotientArithmetic q h0 h1 z
  let px := restartFourPArithmeticValue x
  let pz := restartFourPArithmeticValue z
  have hDa : HasDerivAt Da dda a := by
    exact restartFourDeltaQuotientArithmetic_hasDerivAt hden
  have hp := restartFourPArithmeticValue_hasDerivAt a
  have hbz := restartFourReducedBase_comp_hasDerivAt
    hDa rfl hp rfl hpa hza (dz := dz) (rz := pz)
  have hbx := restartFourReducedBase_comp_hasDerivAt
    hDa rfl hp rfl hpa hxa (dz := dx) (rz := px)
  have hinner :=
    ((hbz.mul_const px).sub (hbx.mul_const pz)).div_const (x - z)
      |>.sub_const (pz * px / restartFourC)
  have h := hinner.const_mul ((-4 : ℝ) * px)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    rfl
  · simp only [restartFourPScaledKernelAlphaDeriv]
    rfl

lemma restartFourQScaledKernelPlusArithmetic_hasDerivAt
    {q a h0 h1 x z : ℝ}
    (hden : (a - h0) * (a - h1) ≠ 0)
    (hqa : restartFourQArithmeticValue q a ≠ 0)
    (hxa : x ≠ a) (hza : z ≠ a) :
    HasDerivAt
      (fun t ↦ restartFourQScaledKernelPlusArithmetic q t x z
        (restartFourDeltaQuotientArithmetic q h0 h1 t)
        (restartFourDeltaPlusArithmetic h0 h1 x)
        (restartFourDeltaQuotientArithmetic q h0 h1 z))
      (restartFourQScaledKernelPlusAlphaDeriv q a x z
        (restartFourDeltaQuotientArithmetic q h0 h1 a)
        (restartFourDeltaQuotientAlphaDeriv q h0 h1 a)
        (restartFourDeltaPlusArithmetic h0 h1 x)
        (restartFourDeltaQuotientArithmetic q h0 h1 z)) a := by
  let Da := fun t : ℝ ↦ restartFourDeltaQuotientArithmetic q h0 h1 t
  let da := Da a
  let dda := restartFourDeltaQuotientAlphaDeriv q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let dz := restartFourDeltaQuotientArithmetic q h0 h1 z
  let px := restartFourPArithmeticValue x
  let qa := restartFourQArithmeticValue q a
  let dqa := restartFourQArithmeticDeriv q a
  let qz := restartFourQArithmeticValue q z
  have hDa : HasDerivAt Da dda a := by
    exact restartFourDeltaQuotientArithmetic_hasDerivAt hden
  have hQa := restartFourQArithmeticValue_hasDerivAt q a
  have hbz := restartFourReducedBase_comp_hasDerivAt
    hDa rfl hQa rfl hqa hza (dz := dz) (rz := qz)
  have hu := ((hDa.div hQa hqa).const_mul (-restartFourC)).sub_const
    (px * dx)
  have hxsub : HasDerivAt (fun t : ℝ ↦ x - t) (-1) a := by
    have hxsub0 := (hasDerivAt_const (x := a) x).sub (hasDerivAt_id a)
    refine (hxsub0.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [] with t
      rfl
    · simp
  have hv : HasDerivAt (fun t : ℝ ↦ restartFourC * (x - t))
      (-restartFourC) a := by
    simpa using hxsub.const_mul restartFourC
  have hvne : restartFourC * (x - a) ≠ 0 :=
    mul_ne_zero (by norm_num [restartFourC]) (sub_ne_zero.mpr hxa)
  have hpxBx := hu.div hv hvne
  have hinner :=
    ((hbz.const_mul (-restartFourC)).sub (hpxBx.mul_const qz))
      |>.div_const (x - z) |>.add_const qz
  have h := hinner.const_mul (4 : ℝ)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    simp only [restartFourQScaledKernelPlusArithmetic, Da, dx, dz, px, qz,
      Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    ring
  · simp only [restartFourQScaledKernelPlusAlphaDeriv, Da, dda, dx, dz,
      px, qa, dqa, qz, Pi.div_apply]
    ring

def restartFourNumeratorPlusAlphaDeriv
    (q a h0 h1 x z : ℝ) : ℝ :=
  let da := restartFourDeltaQuotientArithmetic q h0 h1 a
  let dda := restartFourDeltaQuotientAlphaDeriv q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let dz := restartFourDeltaQuotientArithmetic q h0 h1 z
  let kp := restartFourPScaledKernelArithmetic a x z da dx dz
  let dkp := restartFourPScaledKernelAlphaDeriv a x z da dda dx dz
  let kq := restartFourQScaledKernelPlusArithmetic q a x z da dx dz
  let dkq := restartFourQScaledKernelPlusAlphaDeriv q a x z da dda dx dz
  let qz := restartFourQArithmeticValue q z
  let pz := restartFourPArithmeticValue z
  let normal := restartFourDirectNormalPlusArithmetic q a x
  let dnormal := restartFourDirectNormalPlusAlphaDeriv q a x
  let ratio := (dz - da) / (z - a)
  let dratio := ((-dda) * (z - a) + (dz - da)) / (z - a) ^ 2
  dkp * qz + pz * dkq - (dnormal * ratio + normal * dratio)

lemma restartFourNumeratorPlusArithmetic_hasDerivAt
    {q a h0 h1 x z : ℝ}
    (hden : (a - h0) * (a - h1) ≠ 0)
    (hpa : restartFourPArithmeticValue a ≠ 0)
    (hqa : restartFourQArithmeticValue q a ≠ 0)
    (hxa : x ≠ a) (hza : z ≠ a) :
    HasDerivAt
      (fun t ↦ restartFourNumeratorPlusArithmetic q t h0 h1 x z)
      (restartFourNumeratorPlusAlphaDeriv q a h0 h1 x z) a := by
  let Da := fun t : ℝ ↦ restartFourDeltaQuotientArithmetic q h0 h1 t
  let da := Da a
  let dda := restartFourDeltaQuotientAlphaDeriv q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let dz := restartFourDeltaQuotientArithmetic q h0 h1 z
  let qz := restartFourQArithmeticValue q z
  let pz := restartFourPArithmeticValue z
  let normal := restartFourDirectNormalPlusArithmetic q a x
  have hDa : HasDerivAt Da dda a := by
    exact restartFourDeltaQuotientArithmetic_hasDerivAt hden
  have hkp := restartFourPScaledKernelArithmetic_hasDerivAt
    hden hpa hxa hza (q := q) (h0 := h0) (h1 := h1) (x := x) (z := z)
  have hkq := restartFourQScaledKernelPlusArithmetic_hasDerivAt
    hden hqa hxa hza (q := q) (h0 := h0) (h1 := h1) (x := x) (z := z)
  have hnormal := restartFourDirectNormalPlusArithmetic_hasDerivAt
    hpa hqa hxa
  have hzsub : HasDerivAt (fun t : ℝ ↦ z - t) (-1) a := by
    have hzsub0 := (hasDerivAt_const (x := a) z).sub (hasDerivAt_id a)
    refine (hzsub0.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [] with t
      rfl
    · simp
  have hratio := ((hasDerivAt_const (x := a) dz).sub hDa).div hzsub
    (sub_ne_zero.mpr hza)
  have h := ((hkp.mul_const qz).add (hkq.const_mul pz))
    |>.sub_const (restartFourVCArithmetic x) |>.sub (hnormal.mul hratio)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    simp only [restartFourNumeratorPlusArithmetic, Da, da, dda, dx, dz,
      qz, pz, normal, Pi.div_apply, Pi.sub_apply, Pi.add_apply,
      Pi.mul_apply]
  · simp only [restartFourNumeratorPlusAlphaDeriv, Da, da, dda, dx, dz,
      qz, pz, normal, Pi.div_apply, Pi.sub_apply, Pi.add_apply,
      Pi.mul_apply]
    ring

def restartFourResidualFromCellsAlphaDerivArithmetic
    (q a h0 h1 x0 x1
      n00 n01 n10 n11 dn00 dn01 dn10 dn11 : ℝ) : ℝ :=
  let d0 := restartFourDeltaQuotientArithmetic q h0 h1 0
  let d1 := restartFourDeltaQuotientArithmetic q h0 h1 1
  let dx0 := restartFourDeltaPlusArithmetic h0 h1 x0
  let dx1 := restartFourDeltaPlusArithmetic h0 h1 x1
  let v00 := n00 / d0
  let v01 := n01 / d1
  let v10 := n10 / d0
  let v11 := n11 / d1
  let dv00 := dn00 / d0
  let dv01 := dn01 / d1
  let dv10 := dn10 / d0
  let dv11 := dn11 / d1
  let e0 := dx0 * restartFourEndpointLinearArithmetic v00 v01 x0 -
    dx1 * restartFourEndpointLinearArithmetic v00 v01 x1
  let e1 := dx0 * restartFourEndpointLinearArithmetic v10 v11 x0 -
    dx1 * restartFourEndpointLinearArithmetic v10 v11 x1
  let de0 := dx0 * restartFourEndpointLinearArithmetic dv00 dv01 x0 -
    dx1 * restartFourEndpointLinearArithmetic dv00 dv01 x1
  let de1 := dx0 * restartFourEndpointLinearArithmetic dv10 dv11 x0 -
    dx1 * restartFourEndpointLinearArithmetic dv10 dv11 x1
  let normal0 := restartFourDirectNormalPlusArithmetic q a x0
  let normal1 := restartFourDirectNormalPlusArithmetic q a x1
  let dnormal0 := restartFourDirectNormalPlusAlphaDeriv q a x0
  let dnormal1 := restartFourDirectNormalPlusAlphaDeriv q a x1
  (-2 / restartFourC) *
    (dnormal1 * e0 + normal1 * de0 -
      (dnormal0 * e1 + normal0 * de1))

def restartFourResidualAlphaDerivFromScalarCellsArithmetic
    (x0 x1 d0 d1 dx0 dx1 normal0 normal1 dnormal0 dnormal1
      n00 n01 n10 n11 dn00 dn01 dn10 dn11 : ℝ) : ℝ :=
  let v00 := n00 / d0
  let v01 := n01 / d1
  let v10 := n10 / d0
  let v11 := n11 / d1
  let dv00 := dn00 / d0
  let dv01 := dn01 / d1
  let dv10 := dn10 / d0
  let dv11 := dn11 / d1
  let e0 := dx0 * restartFourEndpointLinearArithmetic v00 v01 x0 -
    dx1 * restartFourEndpointLinearArithmetic v00 v01 x1
  let e1 := dx0 * restartFourEndpointLinearArithmetic v10 v11 x0 -
    dx1 * restartFourEndpointLinearArithmetic v10 v11 x1
  let de0 := dx0 * restartFourEndpointLinearArithmetic dv00 dv01 x0 -
    dx1 * restartFourEndpointLinearArithmetic dv00 dv01 x1
  let de1 := dx0 * restartFourEndpointLinearArithmetic dv10 dv11 x0 -
    dx1 * restartFourEndpointLinearArithmetic dv10 dv11 x1
  (-2 / restartFourC) *
    (dnormal1 * e0 + normal1 * de0 -
      (dnormal0 * e1 + normal0 * de1))

lemma restartFourResidualFromCellsAlphaDeriv_eq_scalarCells
    (q a h0 h1 x0 x1 n00 n01 n10 n11 dn00 dn01 dn10 dn11 : ℝ) :
    restartFourResidualFromCellsAlphaDerivArithmetic q a h0 h1 x0 x1
        n00 n01 n10 n11 dn00 dn01 dn10 dn11 =
      restartFourResidualAlphaDerivFromScalarCellsArithmetic x0 x1
        (restartFourDeltaQuotientArithmetic q h0 h1 0)
        (restartFourDeltaQuotientArithmetic q h0 h1 1)
        (restartFourDeltaPlusArithmetic h0 h1 x0)
        (restartFourDeltaPlusArithmetic h0 h1 x1)
        (restartFourDirectNormalPlusArithmetic q a x0)
        (restartFourDirectNormalPlusArithmetic q a x1)
        (restartFourDirectNormalPlusAlphaDeriv q a x0)
        (restartFourDirectNormalPlusAlphaDeriv q a x1)
        n00 n01 n10 n11 dn00 dn01 dn10 dn11 := by
  rfl

lemma restartFourEndpointLinearArithmetic_comp_hasDerivAt
    {V0 V1 : ℝ → ℝ} {dv0 dv1 a y : ℝ}
    (h0 : HasDerivAt V0 dv0 a) (h1 : HasDerivAt V1 dv1 a) :
    HasDerivAt
      (fun t ↦ restartFourEndpointLinearArithmetic (V0 t) (V1 t) y)
      (restartFourEndpointLinearArithmetic dv0 dv1 y) a := by
  have h := ((h1.sub h0).mul_const y).add h0
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    rfl
  · rfl

lemma restartFourResidualFromCellsArithmetic_comp_hasDerivAt
    {N00 N01 N10 N11 : ℝ → ℝ}
    {dn00 dn01 dn10 dn11 q a h0 h1 x0 x1 : ℝ}
    (hn00 : HasDerivAt N00 dn00 a)
    (hn01 : HasDerivAt N01 dn01 a)
    (hn10 : HasDerivAt N10 dn10 a)
    (hn11 : HasDerivAt N11 dn11 a)
    (hpa : restartFourPArithmeticValue a ≠ 0)
    (hqa : restartFourQArithmeticValue q a ≠ 0)
    (hx0a : x0 ≠ a) (hx1a : x1 ≠ a) :
    HasDerivAt
      (fun t ↦ restartFourResidualFromCellsArithmetic q t h0 h1 x0 x1
        (N00 t) (N01 t) (N10 t) (N11 t))
      (restartFourResidualFromCellsAlphaDerivArithmetic q a h0 h1 x0 x1
        (N00 a) (N01 a) (N10 a) (N11 a)
        dn00 dn01 dn10 dn11) a := by
  let d0 := restartFourDeltaQuotientArithmetic q h0 h1 0
  let d1 := restartFourDeltaQuotientArithmetic q h0 h1 1
  let dx0 := restartFourDeltaPlusArithmetic h0 h1 x0
  let dx1 := restartFourDeltaPlusArithmetic h0 h1 x1
  have hv00 := hn00.div_const d0
  have hv01 := hn01.div_const d1
  have hv10 := hn10.div_const d0
  have hv11 := hn11.div_const d1
  have hl00 := restartFourEndpointLinearArithmetic_comp_hasDerivAt
    hv00 hv01 (y := x0)
  have hl01 := restartFourEndpointLinearArithmetic_comp_hasDerivAt
    hv00 hv01 (y := x1)
  have hl10 := restartFourEndpointLinearArithmetic_comp_hasDerivAt
    hv10 hv11 (y := x0)
  have hl11 := restartFourEndpointLinearArithmetic_comp_hasDerivAt
    hv10 hv11 (y := x1)
  have he0 := (hl00.const_mul dx0).sub (hl01.const_mul dx1)
  have he1 := (hl10.const_mul dx0).sub (hl11.const_mul dx1)
  have hnormal0 := restartFourDirectNormalPlusArithmetic_hasDerivAt
    hpa hqa hx0a
  have hnormal1 := restartFourDirectNormalPlusArithmetic_hasDerivAt
    hpa hqa hx1a
  have h := ((hnormal1.mul he0).sub (hnormal0.mul he1)).const_mul
    (-2 / restartFourC)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    simp only [restartFourResidualFromCellsArithmetic, d0, d1, dx0, dx1,
      Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  · simp only [restartFourResidualFromCellsAlphaDerivArithmetic,
      restartFourEndpointLinearArithmetic, d0, d1, dx0, dx1,
      Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]

lemma restartFourResidualReducedArithmetic_hasDerivAt
    {q a h0 h1 x0 x1 : ℝ}
    (hden : (a - h0) * (a - h1) ≠ 0)
    (hpa : restartFourPArithmeticValue a ≠ 0)
    (hqa : restartFourQArithmeticValue q a ≠ 0)
    (hx0a : x0 ≠ a) (hx1a : x1 ≠ a)
    (hzeroa : (0 : ℝ) ≠ a) (honea : (1 : ℝ) ≠ a) :
    HasDerivAt
      (fun t ↦ restartFourResidualReducedArithmetic q t h0 h1 x0 x1)
      (restartFourResidualFromCellsAlphaDerivArithmetic q a h0 h1 x0 x1
        (restartFourNumeratorPlusArithmetic q a h0 h1 x0 0)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x0 1)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x1 0)
        (restartFourNumeratorPlusArithmetic q a h0 h1 x1 1)
        (restartFourNumeratorPlusAlphaDeriv q a h0 h1 x0 0)
        (restartFourNumeratorPlusAlphaDeriv q a h0 h1 x0 1)
        (restartFourNumeratorPlusAlphaDeriv q a h0 h1 x1 0)
        (restartFourNumeratorPlusAlphaDeriv q a h0 h1 x1 1)) a := by
  have hn00 := restartFourNumeratorPlusArithmetic_hasDerivAt
    hden hpa hqa hx0a hzeroa
  have hn01 := restartFourNumeratorPlusArithmetic_hasDerivAt
    hden hpa hqa hx0a honea
  have hn10 := restartFourNumeratorPlusArithmetic_hasDerivAt
    hden hpa hqa hx1a hzeroa
  have hn11 := restartFourNumeratorPlusArithmetic_hasDerivAt
    hden hpa hqa hx1a honea
  have h := restartFourResidualFromCellsArithmetic_comp_hasDerivAt
    hn00 hn01 hn10 hn11 hpa hqa hx0a hx1a
    (q := q) (a := a) (h0 := h0) (h1 := h1) (x0 := x0) (x1 := x1)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv rfl
  filter_upwards [] with t
  rfl

end

end ProofProject
