module

public import ProofProject.RestartFourCriticalAlphaRateBridge
public import ProofProject.RestartFourSpectralArithmetic

@[expose] public section


/-!
# Exact q jets of the restart-four tangent alpha partials

The Hopf derivative uses the derivative along the critical branch of the four
alpha partials of the direct tangent-rate cells.  This file differentiates the
already explicit expression `restartFourTangentRatePlusAlphaDerivArithmetic`.
It records only the needed mixed derivative, rather than a full
Hessian of every spectral expression.
-/

namespace ProofProject

noncomputable section

open Filter Set
open RestartFourScalarJet

def restartFourPArithmeticDerivJet
    (z : RestartFourScalarJet) : RestartFourScalarJet :=
  let f0 := sub z (const (-3812196375334383 / 1000000000000000 : ℝ))
  let f1 := sub z (const (-3408184613601878 / 10000000000000000 : ℝ))
  let f2 := sub z (const (15054785540322202 / 10000000000000000 : ℝ))
  let f3 := sub z (const (2190808973956946 / 1000000000000000 : ℝ))
  add (mul (add (mul (add f1 f0) f2) (mul f0 f1)) f3)
    (mul (mul f0 f1) f2)

def restartFourQArithmeticDerivJet
    (q z : RestartFourScalarJet) : RestartFourScalarJet :=
  let f0 := sub z q
  let f1 := sub z (const (-23304189906225 / 10000000000000 : ℝ))
  let f2 := sub z (const (6733921795528344 / 10000000000000000 : ℝ))
  let f3 := sub z (const (4323444838404325 / 1000000000000000 : ℝ))
  add (mul (add (mul (add f1 f0) f2) (mul f0 f1)) f3)
    (mul (mul f0 f1) f2)

def restartFourDeltaQuotientAlphaDerivJet
    (q h0 h1 a : RestartFourScalarJet) : RestartFourScalarJet :=
  let p := restartFourPArithmeticJet a
  let dp := restartFourPArithmeticDerivJet a
  let qa := restartFourQArithmeticJet q a
  let dqa := restartFourQArithmeticDerivJet q a
  let num := sub (mul p qa) (const restartFourC)
  let dnum := add (mul dp qa) (mul p dqa)
  let den := mul (sub a h0) (sub a h1)
  let dden := add (sub a h1) (sub a h0)
  div (sub (mul dnum den) (mul num dden)) (mul den den)

def restartFourReducedBaseAlphaDerivJet
    (da dda ra dra dz rz a z : RestartFourScalarJet) : RestartFourScalarJet :=
  let u := sub (mul (div da ra) rz) dz
  let du := mul (div (sub (mul dda ra) (mul da dra)) (mul ra ra)) rz
  let v := mul (const restartFourC) (sub z a)
  let dv := const (-restartFourC)
  div (sub (mul du v) (mul u dv)) (mul v v)

def restartFourDirectNormalPlusAlphaDerivJet
    (q a x : RestartFourScalarJet) : RestartFourScalarJet :=
  let pa := restartFourPArithmeticJet a
  let dpa := restartFourPArithmeticDerivJet a
  let qa := restartFourQArithmeticJet q a
  let dqa := restartFourQArithmeticDerivJet q a
  let px := restartFourPArithmeticJet x
  let b := add (div (mul px px) pa) (div (const restartFourC) qa)
  let db := sub
    (neg (div (mul (mul px px) dpa) (mul pa pa)))
    (div (mul (const restartFourC) dqa) (mul qa qa))
  add
    (mul (div (const 4) (mul (sub x a) (sub x a))) b)
    (mul (div (const 4) (sub x a)) db)

def restartFourPScaledKernelAlphaDerivJet
    (a x z da dda dx dz : RestartFourScalarJet) : RestartFourScalarJet :=
  let pa := restartFourPArithmeticJet a
  let dpa := restartFourPArithmeticDerivJet a
  let px := restartFourPArithmeticJet x
  let pz := restartFourPArithmeticJet z
  let dbz := restartFourReducedBaseAlphaDerivJet
    da dda pa dpa dz pz a z
  let dbx := restartFourReducedBaseAlphaDerivJet
    da dda pa dpa dx px a x
  mul (mul (const (-4)) px)
    (div (sub (mul dbz px) (mul dbx pz)) (sub x z))

def restartFourQScaledKernelPlusAlphaDerivJet
    (q a x z da dda dx dz : RestartFourScalarJet) : RestartFourScalarJet :=
  let px := restartFourPArithmeticJet x
  let qa := restartFourQArithmeticJet q a
  let dqa := restartFourQArithmeticDerivJet q a
  let qz := restartFourQArithmeticJet q z
  let dbz := restartFourReducedBaseAlphaDerivJet
    da dda qa dqa dz qz a z
  let u := sub (div (mul (const (-restartFourC)) da) qa) (mul px dx)
  let du := mul (const (-restartFourC))
    (div (sub (mul dda qa) (mul da dqa)) (mul qa qa))
  let v := mul (const restartFourC) (sub x a)
  let dv := const (-restartFourC)
  let dpxBx := div (sub (mul du v) (mul u dv)) (mul v v)
  mul (const 4)
    (div (sub (mul (const (-restartFourC)) dbz) (mul dpxBx qz))
      (sub x z))

def restartFourNumeratorPlusAlphaDerivJet
    (q a h0 h1 x z : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dda := restartFourDeltaQuotientAlphaDerivJet q h0 h1 a
  let dx := restartFourDeltaPlusJet h0 h1 x
  let dz := restartFourDeltaQuotientJet q h0 h1 z
  let kp := restartFourPScaledKernelJet a x z da dx dz
  let dkp := restartFourPScaledKernelAlphaDerivJet a x z da dda dx dz
  let kq := restartFourQScaledKernelPlusJet q a x z da dx dz
  let dkq := restartFourQScaledKernelPlusAlphaDerivJet q a x z da dda dx dz
  let qz := restartFourQArithmeticJet q z
  let pz := restartFourPArithmeticJet z
  let normal := restartFourDirectNormalPlusJet q a x
  let dnormal := restartFourDirectNormalPlusAlphaDerivJet q a x
  let ratio := div (sub dz da) (sub z a)
  let dratio := div
    (add (mul (neg dda) (sub z a)) (sub dz da))
    (mul (sub z a) (sub z a))
  sub (add (mul dkp qz) (mul pz dkq))
    (add (mul dnormal ratio) (mul normal dratio))

def restartFourTangentRatePlusAlphaDerivJet
    (q a h0 h1 x y dy : RestartFourScalarJet) : RestartFourScalarJet :=
  let d0 := restartFourDeltaQuotientJet q h0 h1 (const 0)
  let d1 := restartFourDeltaQuotientJet q h0 h1 (const 1)
  let dv0 := div
    (restartFourNumeratorPlusAlphaDerivJet q a h0 h1 x (const 0)) d0
  let dv1 := div
    (restartFourNumeratorPlusAlphaDerivJet q a h0 h1 x (const 1)) d1
  mul (const (-2 / restartFourC))
    (mul dy (restartFourEndpointLinearJet dv0 dv1 y))

@[simp] theorem restartFourPArithmeticDerivJet_value
    (z : RestartFourScalarJet) :
    (restartFourPArithmeticDerivJet z).value =
      restartFourPArithmeticDeriv z.value := by
  rfl

@[simp] theorem restartFourQArithmeticDerivJet_value
    (q z : RestartFourScalarJet) :
    (restartFourQArithmeticDerivJet q z).value =
      restartFourQArithmeticDeriv q.value z.value := by
  rfl

@[simp] theorem restartFourDeltaQuotientAlphaDerivJet_value
    (q h0 h1 a : RestartFourScalarJet) :
    (restartFourDeltaQuotientAlphaDerivJet q h0 h1 a).value =
      restartFourDeltaQuotientAlphaDeriv
        q.value h0.value h1.value a.value := by
  simp only [restartFourDeltaQuotientAlphaDerivJet,
    restartFourDeltaQuotientAlphaDeriv,
    restartFourPArithmeticJet_value, restartFourPArithmeticDerivJet_value,
    restartFourQArithmeticJet_value, restartFourQArithmeticDerivJet_value,
    RestartFourScalarJet.const, RestartFourScalarJet.add,
    RestartFourScalarJet.neg, RestartFourScalarJet.sub,
    RestartFourScalarJet.mul, RestartFourScalarJet.div, pow_two]

@[simp] theorem restartFourReducedBaseAlphaDerivJet_value
    (da dda ra dra dz rz a z : RestartFourScalarJet) :
    (restartFourReducedBaseAlphaDerivJet da dda ra dra dz rz a z).value =
      restartFourReducedBaseAlphaDeriv da.value dda.value ra.value dra.value
        dz.value rz.value a.value z.value := by
  simp only [restartFourReducedBaseAlphaDerivJet,
    restartFourReducedBaseAlphaDeriv, RestartFourScalarJet.const,
    RestartFourScalarJet.add, RestartFourScalarJet.neg,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul,
    RestartFourScalarJet.div, pow_two]

@[simp] theorem restartFourDirectNormalPlusAlphaDerivJet_value
    (q a x : RestartFourScalarJet) :
    (restartFourDirectNormalPlusAlphaDerivJet q a x).value =
      restartFourDirectNormalPlusAlphaDeriv q.value a.value x.value := by
  simp only [restartFourDirectNormalPlusAlphaDerivJet,
    restartFourDirectNormalPlusAlphaDeriv,
    restartFourPArithmeticJet_value, restartFourPArithmeticDerivJet_value,
    restartFourQArithmeticJet_value, restartFourQArithmeticDerivJet_value,
    RestartFourScalarJet.const, RestartFourScalarJet.add,
    RestartFourScalarJet.neg, RestartFourScalarJet.sub,
    RestartFourScalarJet.mul, RestartFourScalarJet.div, pow_two]

@[simp] theorem restartFourPScaledKernelAlphaDerivJet_value
    (a x z da dda dx dz : RestartFourScalarJet) :
    (restartFourPScaledKernelAlphaDerivJet a x z da dda dx dz).value =
      restartFourPScaledKernelAlphaDeriv a.value x.value z.value
        da.value dda.value dx.value dz.value := by
  simp only [restartFourPScaledKernelAlphaDerivJet,
    restartFourPScaledKernelAlphaDeriv,
    restartFourPArithmeticJet_value, restartFourPArithmeticDerivJet_value,
    restartFourReducedBaseAlphaDerivJet_value,
    RestartFourScalarJet.const, RestartFourScalarJet.add,
    RestartFourScalarJet.neg, RestartFourScalarJet.sub,
    RestartFourScalarJet.mul, RestartFourScalarJet.div]

@[simp] theorem restartFourQScaledKernelPlusAlphaDerivJet_value
    (q a x z da dda dx dz : RestartFourScalarJet) :
    (restartFourQScaledKernelPlusAlphaDerivJet q a x z da dda dx dz).value =
      restartFourQScaledKernelPlusAlphaDeriv q.value a.value x.value z.value
        da.value dda.value dx.value dz.value := by
  simp only [restartFourQScaledKernelPlusAlphaDerivJet,
    restartFourQScaledKernelPlusAlphaDeriv,
    restartFourPArithmeticJet_value, restartFourQArithmeticJet_value,
    restartFourQArithmeticDerivJet_value,
    restartFourReducedBaseAlphaDerivJet_value,
    RestartFourScalarJet.const, RestartFourScalarJet.add,
    RestartFourScalarJet.neg, RestartFourScalarJet.sub,
    RestartFourScalarJet.mul, RestartFourScalarJet.div, pow_two]

@[simp] theorem restartFourNumeratorPlusAlphaDerivJet_value
    (q a h0 h1 x z : RestartFourScalarJet) :
    (restartFourNumeratorPlusAlphaDerivJet q a h0 h1 x z).value =
      restartFourNumeratorPlusAlphaDeriv q.value a.value h0.value h1.value
        x.value z.value := by
  simp only [restartFourNumeratorPlusAlphaDerivJet,
    restartFourNumeratorPlusAlphaDeriv,
    restartFourDeltaQuotientJet_value,
    restartFourDeltaQuotientAlphaDerivJet_value,
    restartFourDeltaPlusJet_value, restartFourPScaledKernelJet_value,
    restartFourPScaledKernelAlphaDerivJet_value,
    restartFourQScaledKernelPlusJet_value,
    restartFourQScaledKernelPlusAlphaDerivJet_value,
    restartFourQArithmeticJet_value, restartFourPArithmeticJet_value,
    restartFourDirectNormalPlusJet_value,
    restartFourDirectNormalPlusAlphaDerivJet_value,
    RestartFourScalarJet.const, RestartFourScalarJet.add,
    RestartFourScalarJet.neg, RestartFourScalarJet.sub,
    RestartFourScalarJet.mul, RestartFourScalarJet.div, pow_two]

@[simp] theorem restartFourTangentRatePlusAlphaDerivJet_value
    (q a h0 h1 x y dy : RestartFourScalarJet) :
    (restartFourTangentRatePlusAlphaDerivJet q a h0 h1 x y dy).value =
      restartFourTangentRatePlusAlphaDerivArithmetic
        q.value a.value h0.value h1.value x.value y.value dy.value := by
  simp only [restartFourTangentRatePlusAlphaDerivJet,
    restartFourTangentRatePlusAlphaDerivArithmetic,
    restartFourDeltaQuotientJet_value,
    restartFourNumeratorPlusAlphaDerivJet_value,
    restartFourEndpointLinearJet, restartFourEndpointLinearArithmetic,
    RestartFourScalarJet.const,
    RestartFourScalarJet.add, RestartFourScalarJet.neg,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul,
    RestartFourScalarJet.div]

theorem restartFourPArithmeticDerivJet_realizesAt
    {z : RestartFourScalarJet} {Z : ℝ → ℝ} {t : ℝ}
    (hz : z.RealizesAt Z t) :
    (restartFourPArithmeticDerivJet z).RealizesAt
      (fun s ↦ restartFourPArithmeticDeriv (Z s)) t := by
  have h0 := hz.sub (realizesAt_const
    (-3812196375334383 / 1000000000000000 : ℝ) t)
  have h1 := hz.sub (realizesAt_const
    (-3408184613601878 / 10000000000000000 : ℝ) t)
  have h2 := hz.sub (realizesAt_const
    (15054785540322202 / 10000000000000000 : ℝ) t)
  have h3 := hz.sub (realizesAt_const
    (2190808973956946 / 1000000000000000 : ℝ) t)
  apply ((((h1.add h0).mul h2).add (h0.mul h1)).mul h3 |>.add
    ((h0.mul h1).mul h2)).congr_fun
  funext s
  rfl

theorem restartFourQArithmeticDerivJet_realizesAt
    {q z : RestartFourScalarJet} {Q Z : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (hz : z.RealizesAt Z t) :
    (restartFourQArithmeticDerivJet q z).RealizesAt
      (fun s ↦ restartFourQArithmeticDeriv (Q s) (Z s)) t := by
  have h0 := hz.sub hq
  have h1 := hz.sub (realizesAt_const
    (-23304189906225 / 10000000000000 : ℝ) t)
  have h2 := hz.sub (realizesAt_const
    (6733921795528344 / 10000000000000000 : ℝ) t)
  have h3 := hz.sub (realizesAt_const
    (4323444838404325 / 1000000000000000 : ℝ) t)
  apply ((((h1.add h0).mul h2).add (h0.mul h1)).mul h3 |>.add
    ((h0.mul h1).mul h2)).congr_fun
  funext s
  rfl

theorem restartFourDeltaQuotientAlphaDerivJet_realizesAt
    {q h0 h1 a : RestartFourScalarJet}
    {Q H0 H1 A : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (hh0 : h0.RealizesAt H0 t)
    (hh1 : h1.RealizesAt H1 t) (ha : a.RealizesAt A t)
    (hden : (a.value - h0.value) * (a.value - h1.value) ≠ 0) :
    (restartFourDeltaQuotientAlphaDerivJet q h0 h1 a).RealizesAt
      (fun s ↦ restartFourDeltaQuotientAlphaDeriv
        (Q s) (H0 s) (H1 s) (A s)) t := by
  have hp := restartFourPArithmeticJet_realizesAt ha
  have hdp := restartFourPArithmeticDerivJet_realizesAt ha
  have hqa := restartFourQArithmeticJet_realizesAt hq ha
  have hdqa := restartFourQArithmeticDerivJet_realizesAt hq ha
  have hnum := (hp.mul hqa).sub (realizesAt_const restartFourC t)
  have hdnum := (hdp.mul hqa).add (hp.mul hdqa)
  have hdenJet := (ha.sub hh0).mul (ha.sub hh1)
  have hdden := (ha.sub hh1).add (ha.sub hh0)
  have hdenSq := hdenJet.mul hdenJet
  have hdenSqNe :
      (mul (mul (sub a h0) (sub a h1))
        (mul (sub a h0) (sub a h1))).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul, RestartFourScalarJet.sub] using
      mul_ne_zero hden hden
  apply (((hdnum.mul hdenJet).sub (hnum.mul hdden)).div
    hdenSq hdenSqNe).congr_fun
  funext s
  simp only [restartFourDeltaQuotientAlphaDeriv, pow_two,
    Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]

theorem restartFourReducedBaseAlphaDerivJet_realizesAt
    {da dda ra dra dz rz a z : RestartFourScalarJet}
    {Da DDa Ra DRa Dz Rz A Z : ℝ → ℝ} {t : ℝ}
    (hda : da.RealizesAt Da t) (hdda : dda.RealizesAt DDa t)
    (hra : ra.RealizesAt Ra t) (hdra : dra.RealizesAt DRa t)
    (hdz : dz.RealizesAt Dz t) (hrz : rz.RealizesAt Rz t)
    (ha : a.RealizesAt A t) (hz : z.RealizesAt Z t)
    (hraNe : ra.value ≠ 0) (hza : z.value ≠ a.value) :
    (restartFourReducedBaseAlphaDerivJet da dda ra dra dz rz a z).RealizesAt
      (fun s ↦ restartFourReducedBaseAlphaDeriv
        (Da s) (DDa s) (Ra s) (DRa s) (Dz s) (Rz s) (A s) (Z s)) t := by
  have hu := ((hda.div hra hraNe).mul hrz).sub hdz
  have hraSq := hra.mul hra
  have hraSqNe : (mul ra ra).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul] using mul_ne_zero hraNe hraNe
  have hdu := (((hdda.mul hra).sub (hda.mul hdra)).div hraSq hraSqNe).mul hrz
  have hv := (realizesAt_const restartFourC t).mul (hz.sub ha)
  have hdv := realizesAt_const (-restartFourC) t
  have hvNe : (mul (const restartFourC) (sub z a)).value ≠ 0 := by
    simp only [RestartFourScalarJet.mul, RestartFourScalarJet.const,
      RestartFourScalarJet.sub]
    exact mul_ne_zero (by norm_num [restartFourC]) (sub_ne_zero.mpr hza)
  have hvSq := hv.mul hv
  have hvSqNe :
      (mul (mul (const restartFourC) (sub z a))
        (mul (const restartFourC) (sub z a))).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul] using mul_ne_zero hvNe hvNe
  apply (((hdu.mul hv).sub (hu.mul hdv)).div hvSq hvSqNe).congr_fun
  funext s
  simp only [restartFourReducedBaseAlphaDeriv, pow_two,
    Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]

theorem restartFourDirectNormalPlusAlphaDerivJet_realizesAt
    {q a x : RestartFourScalarJet} {Q A X : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hx : x.RealizesAt X t)
    (hpa : restartFourPArithmeticValue a.value ≠ 0)
    (hqa : restartFourQArithmeticValue q.value a.value ≠ 0)
    (hxa : x.value ≠ a.value) :
    (restartFourDirectNormalPlusAlphaDerivJet q a x).RealizesAt
      (fun s ↦ restartFourDirectNormalPlusAlphaDeriv
        (Q s) (A s) (X s)) t := by
  have hpA := restartFourPArithmeticJet_realizesAt ha
  have hdpA := restartFourPArithmeticDerivJet_realizesAt ha
  have hqA := restartFourQArithmeticJet_realizesAt hq ha
  have hdqA := restartFourQArithmeticDerivJet_realizesAt hq ha
  have hpX := restartFourPArithmeticJet_realizesAt hx
  have hpASq := hpA.mul hpA
  have hqASq := hqA.mul hqA
  have hpASqNe :
      (mul (restartFourPArithmeticJet a)
        (restartFourPArithmeticJet a)).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul, restartFourPArithmeticJet_value]
      using mul_ne_zero hpa hpa
  have hqASqNe :
      (mul (restartFourQArithmeticJet q a)
        (restartFourQArithmeticJet q a)).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul, restartFourQArithmeticJet_value]
      using mul_ne_zero hqa hqa
  have hb := ((hpX.mul hpX).div hpA hpa).add
    ((realizesAt_const restartFourC t).div hqA hqa)
  have hdb := ((hpX.mul hpX).mul hdpA |>.div hpASq hpASqNe |>.neg).sub
    (((realizesAt_const restartFourC t).mul hdqA).div hqASq hqASqNe)
  have hxaJet := hx.sub ha
  have hxaNe : (sub x a).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hxa
  have hxaSq := hxaJet.mul hxaJet
  have hxaSqNe : (mul (sub x a) (sub x a)).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul] using mul_ne_zero hxaNe hxaNe
  have hprefSq := (realizesAt_const (4 : ℝ) t).div hxaSq hxaSqNe
  have hpref := (realizesAt_const (4 : ℝ) t).div hxaJet hxaNe
  apply ((hprefSq.mul hb).add (hpref.mul hdb)).congr_fun
  funext s
  simp only [restartFourDirectNormalPlusAlphaDeriv, pow_two,
    Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply]

theorem restartFourPScaledKernelAlphaDerivJet_realizesAt
    {a x z da dda dx dz : RestartFourScalarJet}
    {A X Z Da DDa Dx Dz : ℝ → ℝ} {t : ℝ}
    (ha : a.RealizesAt A t) (hx : x.RealizesAt X t)
    (hz : z.RealizesAt Z t) (hda : da.RealizesAt Da t)
    (hdda : dda.RealizesAt DDa t) (hdx : dx.RealizesAt Dx t)
    (hdz : dz.RealizesAt Dz t)
    (hpa : restartFourPArithmeticValue a.value ≠ 0)
    (hxa : x.value ≠ a.value) (hza : z.value ≠ a.value)
    (hxz : x.value ≠ z.value) :
    (restartFourPScaledKernelAlphaDerivJet a x z da dda dx dz).RealizesAt
      (fun s ↦ restartFourPScaledKernelAlphaDeriv
        (A s) (X s) (Z s) (Da s) (DDa s) (Dx s) (Dz s)) t := by
  have hpA := restartFourPArithmeticJet_realizesAt ha
  have hdpA := restartFourPArithmeticDerivJet_realizesAt ha
  have hpX := restartFourPArithmeticJet_realizesAt hx
  have hpZ := restartFourPArithmeticJet_realizesAt hz
  have hdbz := restartFourReducedBaseAlphaDerivJet_realizesAt
    hda hdda hpA hdpA hdz hpZ ha hz hpa hza
  have hdbx := restartFourReducedBaseAlphaDerivJet_realizesAt
    hda hdda hpA hdpA hdx hpX ha hx hpa hxa
  have hxzNe : (sub x z).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hxz
  have hinner := ((hdbz.mul hpX).sub (hdbx.mul hpZ)).div
    (hx.sub hz) hxzNe
  apply (((realizesAt_const (-4 : ℝ) t).mul hpX).mul hinner).congr_fun
  funext s
  simp only [restartFourPScaledKernelAlphaDeriv,
    Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]

theorem restartFourQScaledKernelPlusAlphaDerivJet_realizesAt
    {q a x z da dda dx dz : RestartFourScalarJet}
    {Q A X Z Da DDa Dx Dz : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hx : x.RealizesAt X t) (hz : z.RealizesAt Z t)
    (hda : da.RealizesAt Da t) (hdda : dda.RealizesAt DDa t)
    (hdx : dx.RealizesAt Dx t) (hdz : dz.RealizesAt Dz t)
    (hqa : restartFourQArithmeticValue q.value a.value ≠ 0)
    (hxa : x.value ≠ a.value) (hza : z.value ≠ a.value)
    (hxz : x.value ≠ z.value) :
    (restartFourQScaledKernelPlusAlphaDerivJet q a x z da dda dx dz).RealizesAt
      (fun s ↦ restartFourQScaledKernelPlusAlphaDeriv
        (Q s) (A s) (X s) (Z s) (Da s) (DDa s) (Dx s) (Dz s)) t := by
  have hpX := restartFourPArithmeticJet_realizesAt hx
  have hqA := restartFourQArithmeticJet_realizesAt hq ha
  have hdqA := restartFourQArithmeticDerivJet_realizesAt hq ha
  have hqZ := restartFourQArithmeticJet_realizesAt hq hz
  have hdbz := restartFourReducedBaseAlphaDerivJet_realizesAt
    hda hdda hqA hdqA hdz hqZ ha hz hqa hza
  have hqaSq := hqA.mul hqA
  have hqaSqNe :
      (mul (restartFourQArithmeticJet q a)
        (restartFourQArithmeticJet q a)).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul, restartFourQArithmeticJet_value]
      using mul_ne_zero hqa hqa
  have hu := (((realizesAt_const (-restartFourC) t).mul hda).div
    hqA hqa).sub (hpX.mul hdx)
  have hdu := (realizesAt_const (-restartFourC) t).mul
    (((hdda.mul hqA).sub (hda.mul hdqA)).div hqaSq hqaSqNe)
  have hv := (realizesAt_const restartFourC t).mul (hx.sub ha)
  have hdv := realizesAt_const (-restartFourC) t
  have hvNe : (mul (const restartFourC) (sub x a)).value ≠ 0 := by
    simp only [RestartFourScalarJet.mul, RestartFourScalarJet.const,
      RestartFourScalarJet.sub]
    exact mul_ne_zero (by norm_num [restartFourC]) (sub_ne_zero.mpr hxa)
  have hvSq := hv.mul hv
  have hvSqNe :
      (mul (mul (const restartFourC) (sub x a))
        (mul (const restartFourC) (sub x a))).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul] using mul_ne_zero hvNe hvNe
  have hdpxBx := ((hdu.mul hv).sub (hu.mul hdv)).div hvSq hvSqNe
  have hxzNe : (sub x z).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hxz
  have hinner := (((realizesAt_const (-restartFourC) t).mul hdbz).sub
    (hdpxBx.mul hqZ)).div (hx.sub hz) hxzNe
  apply ((realizesAt_const (4 : ℝ) t).mul hinner).congr_fun
  funext s
  simp only [restartFourQScaledKernelPlusAlphaDeriv, pow_two,
    Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]

theorem restartFourNumeratorPlusAlphaDerivJet_realizesAt
    {q a h0 h1 x z : RestartFourScalarJet}
    {Q A H0 H1 X Z : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hh0 : h0.RealizesAt H0 t) (hh1 : h1.RealizesAt H1 t)
    (hx : x.RealizesAt X t) (hz : z.RealizesAt Z t)
    (hdena : (a.value - h0.value) * (a.value - h1.value) ≠ 0)
    (hdenx : (x.value - h0.value) * (x.value - h1.value) ≠ 0)
    (hdenz : (z.value - h0.value) * (z.value - h1.value) ≠ 0)
    (hpa : restartFourPArithmeticValue a.value ≠ 0)
    (hqa : restartFourQArithmeticValue q.value a.value ≠ 0)
    (hxa : x.value ≠ a.value) (hza : z.value ≠ a.value)
    (hxz : x.value ≠ z.value) :
    (restartFourNumeratorPlusAlphaDerivJet q a h0 h1 x z).RealizesAt
      (fun s ↦ restartFourNumeratorPlusAlphaDeriv
        (Q s) (A s) (H0 s) (H1 s) (X s) (Z s)) t := by
  have hda := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 ha hdena
  have hdda := restartFourDeltaQuotientAlphaDerivJet_realizesAt
    hq hh0 hh1 ha hdena
  have hdx := restartFourDeltaPlusJet_realizesAt hh0 hh1 hx hdenx
  have hdz := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 hz hdenz
  have hkp := restartFourPScaledKernelJet_realizesAt
    ha hx hz hda hdx hdz hpa hxa hza hxz
  have hdkp := restartFourPScaledKernelAlphaDerivJet_realizesAt
    ha hx hz hda hdda hdx hdz hpa hxa hza hxz
  have hkq := restartFourQScaledKernelPlusJet_realizesAt
    hq ha hx hz hda hdx hdz hqa hxa hza hxz
  have hdkq := restartFourQScaledKernelPlusAlphaDerivJet_realizesAt
    hq ha hx hz hda hdda hdx hdz hqa hxa hza hxz
  have hqZ := restartFourQArithmeticJet_realizesAt hq hz
  have hpZ := restartFourPArithmeticJet_realizesAt hz
  have hnormal := restartFourDirectNormalPlusJet_realizesAt
    hq ha hx hpa hqa hxa
  have hdnormal := restartFourDirectNormalPlusAlphaDerivJet_realizesAt
    hq ha hx hpa hqa hxa
  have hzaNe : (sub z a).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hza
  have hratio := (hdz.sub hda).div (hz.sub ha) hzaNe
  have hzaSq := (hz.sub ha).mul (hz.sub ha)
  have hzaSqNe : (mul (sub z a) (sub z a)).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul] using mul_ne_zero hzaNe hzaNe
  have hdratio := (((hdda.neg.mul (hz.sub ha)).add (hdz.sub hda)).div
    hzaSq hzaSqNe)
  apply (((hdkp.mul hqZ).add (hpZ.mul hdkq)).sub
    ((hdnormal.mul hratio).add (hnormal.mul hdratio))).congr_fun
  funext s
  simp only [restartFourNumeratorPlusAlphaDeriv, pow_two,
    Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply]

theorem restartFourTangentRatePlusAlphaDerivJet_realizesAt
    {q a h0 h1 x y dy : RestartFourScalarJet}
    {Q A H0 H1 X Y DY : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hh0 : h0.RealizesAt H0 t) (hh1 : h1.RealizesAt H1 t)
    (hx : x.RealizesAt X t) (hy : y.RealizesAt Y t)
    (hdy : dy.RealizesAt DY t)
    (hdena : (a.value - h0.value) * (a.value - h1.value) ≠ 0)
    (hdenx : (x.value - h0.value) * (x.value - h1.value) ≠ 0)
    (hden0 : ((0 : ℝ) - h0.value) * ((0 : ℝ) - h1.value) ≠ 0)
    (hden1 : ((1 : ℝ) - h0.value) * ((1 : ℝ) - h1.value) ≠ 0)
    (hpa : restartFourPArithmeticValue a.value ≠ 0)
    (hqa : restartFourQArithmeticValue q.value a.value ≠ 0)
    (hxa : x.value ≠ a.value)
    (hzeroa : (0 : ℝ) ≠ a.value) (honea : (1 : ℝ) ≠ a.value)
    (hxzero : x.value ≠ 0) (hxone : x.value ≠ 1)
    (hd0ne : restartFourDeltaQuotientArithmetic
      q.value h0.value h1.value 0 ≠ 0)
    (hd1ne : restartFourDeltaQuotientArithmetic
      q.value h0.value h1.value 1 ≠ 0) :
    (restartFourTangentRatePlusAlphaDerivJet q a h0 h1 x y dy).RealizesAt
      (fun s ↦ restartFourTangentRatePlusAlphaDerivArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X s) (Y s) (DY s)) t := by
  let zero : RestartFourScalarJet := const 0
  let one : RestartFourScalarJet := const 1
  have hzero : zero.RealizesAt (fun _ : ℝ ↦ 0) t := realizesAt_const 0 t
  have hone : one.RealizesAt (fun _ : ℝ ↦ 1) t := realizesAt_const 1 t
  have hd0 := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 hzero hden0
  have hd1 := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 hone hden1
  have hdn0 := restartFourNumeratorPlusAlphaDerivJet_realizesAt
    hq ha hh0 hh1 hx hzero hdena hdenx hden0 hpa hqa hxa hzeroa hxzero
  have hdn1 := restartFourNumeratorPlusAlphaDerivJet_realizesAt
    hq ha hh0 hh1 hx hone hdena hdenx hden1 hpa hqa hxa honea hxone
  have hd0value : (restartFourDeltaQuotientJet q h0 h1 zero).value ≠ 0 := by
    simpa only [restartFourDeltaQuotientJet_value, zero,
      RestartFourScalarJet.const] using hd0ne
  have hd1value : (restartFourDeltaQuotientJet q h0 h1 one).value ≠ 0 := by
    simpa only [restartFourDeltaQuotientJet_value, one,
      RestartFourScalarJet.const] using hd1ne
  have hv0 := hdn0.div hd0 hd0value
  have hv1 := hdn1.div hd1 hd1value
  have hlin := restartFourEndpointLinearJet_realizesAt hv0 hv1 hy
  have hc := realizesAt_const (-2 / restartFourC) t
  apply (hc.mul (hdy.mul hlin)).congr_fun
  funext s
  rfl

end

end ProofProject
