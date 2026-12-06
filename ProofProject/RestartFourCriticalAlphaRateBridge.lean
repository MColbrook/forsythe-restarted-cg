module

public import ProofProject.RestartFourCriticalAlphaRateArithmetic

@[expose] public section


/-!
# Exact bridge for the fixed-alpha restart-four residual q derivative

This module proves that the scalar first jet in
`RestartFourCriticalAlphaRateArithmetic` realizes the corresponding reduced
rational expressions.  Numerical certification is kept in a
separate module.
-/

namespace ProofProject

noncomputable section

open Filter Set
open RestartFourScalarJet

theorem restartFourPArithmeticJet_realizesAt
    {z : RestartFourScalarJet} {Z : ℝ → ℝ} {t : ℝ}
    (hz : z.RealizesAt Z t) :
    (restartFourPArithmeticJet z).RealizesAt
      (fun s ↦ restartFourPArithmeticValue (Z s)) t := by
  have h0 := hz.sub (realizesAt_const
    (-3812196375334383 / 1000000000000000 : ℝ) t)
  have h1 := hz.sub (realizesAt_const
    (-3408184613601878 / 10000000000000000 : ℝ) t)
  have h2 := hz.sub (realizesAt_const
    (15054785540322202 / 10000000000000000 : ℝ) t)
  have h3 := hz.sub (realizesAt_const
    (2190808973956946 / 1000000000000000 : ℝ) t)
  apply (((h0.mul h1).mul h2).mul h3).congr_fun
  funext s
  rfl

theorem restartFourQArithmeticJet_realizesAt
    {q z : RestartFourScalarJet} {Q Z : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (hz : z.RealizesAt Z t) :
    (restartFourQArithmeticJet q z).RealizesAt
      (fun s ↦ restartFourQArithmeticValue (Q s) (Z s)) t := by
  have h0 := hz.sub hq
  have h1 := hz.sub (realizesAt_const
    (-23304189906225 / 10000000000000 : ℝ) t)
  have h2 := hz.sub (realizesAt_const
    (6733921795528344 / 10000000000000000 : ℝ) t)
  have h3 := hz.sub (realizesAt_const
    (4323444838404325 / 1000000000000000 : ℝ) t)
  apply (((h0.mul h1).mul h2).mul h3).congr_fun
  funext s
  rfl

theorem restartFourReducedBaseJet_realizesAt
    {da ra dz rz a z : RestartFourScalarJet}
    {Da Ra Dz Rz A Z : ℝ → ℝ} {t : ℝ}
    (hda : da.RealizesAt Da t) (hra : ra.RealizesAt Ra t)
    (hdz : dz.RealizesAt Dz t) (hrz : rz.RealizesAt Rz t)
    (ha : a.RealizesAt A t) (hz : z.RealizesAt Z t)
    (hrane : ra.value ≠ 0) (hza : z.value ≠ a.value) :
    (restartFourReducedBaseJet da ra dz rz a z).RealizesAt
      (fun s ↦ restartFourReducedBase
        (Da s) (Ra s) (Dz s) (Rz s) (A s) (Z s)) t := by
  have hc := realizesAt_const restartFourC t
  have hden := hc.mul (hz.sub ha)
  have hdenne : (mul (const restartFourC) (sub z a)).value ≠ 0 := by
    simp only [RestartFourScalarJet.mul, RestartFourScalarJet.const,
      RestartFourScalarJet.sub]
    exact mul_ne_zero (by norm_num [restartFourC]) (sub_ne_zero.mpr hza)
  apply ((((hda.div hra hrane).mul hrz).sub hdz).div hden hdenne).congr_fun
  funext s
  rfl

theorem restartFourDeltaQuotientJet_realizesAt
    {q h0 h1 z : RestartFourScalarJet}
    {Q H0 H1 Z : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (hh0 : h0.RealizesAt H0 t)
    (hh1 : h1.RealizesAt H1 t) (hz : z.RealizesAt Z t)
    (hden : (z.value - h0.value) * (z.value - h1.value) ≠ 0) :
    (restartFourDeltaQuotientJet q h0 h1 z).RealizesAt
      (fun s ↦ restartFourDeltaQuotientArithmetic
        (Q s) (H0 s) (H1 s) (Z s)) t := by
  have hp := restartFourPArithmeticJet_realizesAt hz
  have hqz := restartFourQArithmeticJet_realizesAt hq hz
  have hc := realizesAt_const restartFourC t
  have hbottom := (hz.sub hh0).mul (hz.sub hh1)
  have hbottomne :
      (mul (sub z h0) (sub z h1)).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul, RestartFourScalarJet.sub] using hden
  apply (((hp.mul hqz).sub hc).div hbottom hbottomne).congr_fun
  funext s
  rfl

theorem restartFourDeltaPlusJet_realizesAt
    {h0 h1 x : RestartFourScalarJet}
    {H0 H1 X : ℝ → ℝ} {t : ℝ}
    (hh0 : h0.RealizesAt H0 t) (hh1 : h1.RealizesAt H1 t)
    (hx : x.RealizesAt X t)
    (hden : (x.value - h0.value) * (x.value - h1.value) ≠ 0) :
    (restartFourDeltaPlusJet h0 h1 x).RealizesAt
      (fun s ↦ restartFourDeltaPlusArithmetic (H0 s) (H1 s) (X s)) t := by
  have hc := realizesAt_const (-2 * restartFourC) t
  have hbottom := (hx.sub hh0).mul (hx.sub hh1)
  have hbottomne :
      (mul (sub x h0) (sub x h1)).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul, RestartFourScalarJet.sub] using hden
  apply (hc.div hbottom hbottomne).congr_fun
  funext s
  rfl

theorem restartFourDirectNormalPlusJet_realizesAt
    {q a x : RestartFourScalarJet} {Q A X : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hx : x.RealizesAt X t)
    (hpa : restartFourPArithmeticValue a.value ≠ 0)
    (hqa : restartFourQArithmeticValue q.value a.value ≠ 0)
    (hxa : x.value ≠ a.value) :
    (restartFourDirectNormalPlusJet q a x).RealizesAt
      (fun s ↦ restartFourDirectNormalPlusArithmetic (Q s) (A s) (X s)) t := by
  have hpX := restartFourPArithmeticJet_realizesAt hx
  have hpA := restartFourPArithmeticJet_realizesAt ha
  have hqA := restartFourQArithmeticJet_realizesAt hq ha
  have h4 := realizesAt_const (4 : ℝ) t
  have hC := realizesAt_const restartFourC t
  have hxa' : (sub x a).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hxa
  have hpAne : (restartFourPArithmeticJet a).value ≠ 0 := by simpa using hpa
  have hqAne : (restartFourQArithmeticJet q a).value ≠ 0 := by simpa using hqa
  apply ((h4.div (hx.sub ha) hxa').mul
    (((hpX.mul hpX).div hpA hpAne).add (hC.div hqA hqAne))).congr_fun
  funext s
  change 4 / (X s - A s) *
      (restartFourPArithmeticValue (X s) *
          restartFourPArithmeticValue (X s) /
            restartFourPArithmeticValue (A s) +
        restartFourC / restartFourQArithmeticValue (Q s) (A s)) =
    restartFourDirectNormalPlusArithmetic (Q s) (A s) (X s)
  rw [restartFourDirectNormalPlusArithmetic, pow_two]

theorem restartFourPScaledKernelJet_realizesAt
    {a x z da dx dz : RestartFourScalarJet}
    {A X Z Da Dx Dz : ℝ → ℝ} {t : ℝ}
    (ha : a.RealizesAt A t) (hx : x.RealizesAt X t)
    (hz : z.RealizesAt Z t) (hda : da.RealizesAt Da t)
    (hdx : dx.RealizesAt Dx t) (hdz : dz.RealizesAt Dz t)
    (hpa : restartFourPArithmeticValue a.value ≠ 0)
    (hxa : x.value ≠ a.value) (hza : z.value ≠ a.value)
    (hxz : x.value ≠ z.value) :
    (restartFourPScaledKernelJet a x z da dx dz).RealizesAt
      (fun s ↦ restartFourPScaledKernelArithmetic
        (A s) (X s) (Z s) (Da s) (Dx s) (Dz s)) t := by
  have hpA := restartFourPArithmeticJet_realizesAt ha
  have hpX := restartFourPArithmeticJet_realizesAt hx
  have hpZ := restartFourPArithmeticJet_realizesAt hz
  have hpAne : (restartFourPArithmeticJet a).value ≠ 0 := by simpa using hpa
  have hbz := restartFourReducedBaseJet_realizesAt
    hda hpA hdz hpZ ha hz hpAne hza
  have hbx := restartFourReducedBaseJet_realizesAt
    hda hpA hdx hpX ha hx hpAne hxa
  have hxzne : (sub x z).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hxz
  have hCne : (const restartFourC).value ≠ 0 := by
    norm_num [RestartFourScalarJet.const, restartFourC]
  have hinner := (((hbz.mul hpX).sub (hbx.mul hpZ)).div
      (hx.sub hz) hxzne).sub ((hpZ.mul hpX).div
        (realizesAt_const restartFourC t) hCne)
  have hcoef := (realizesAt_const (-4 : ℝ) t).mul hpX
  apply (hcoef.mul hinner).congr_fun
  funext s
  rfl

theorem restartFourQScaledKernelPlusJet_realizesAt
    {q a x z da dx dz : RestartFourScalarJet}
    {Q A X Z Da Dx Dz : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hx : x.RealizesAt X t) (hz : z.RealizesAt Z t)
    (hda : da.RealizesAt Da t) (hdx : dx.RealizesAt Dx t)
    (hdz : dz.RealizesAt Dz t)
    (hqa : restartFourQArithmeticValue q.value a.value ≠ 0)
    (hxa : x.value ≠ a.value) (hza : z.value ≠ a.value)
    (hxz : x.value ≠ z.value) :
    (restartFourQScaledKernelPlusJet q a x z da dx dz).RealizesAt
      (fun s ↦ restartFourQScaledKernelPlusArithmetic
        (Q s) (A s) (X s) (Z s) (Da s) (Dx s) (Dz s)) t := by
  have hpX := restartFourPArithmeticJet_realizesAt hx
  have hqA := restartFourQArithmeticJet_realizesAt hq ha
  have hqZ := restartFourQArithmeticJet_realizesAt hq hz
  have hqAne : (restartFourQArithmeticJet q a).value ≠ 0 := by simpa using hqa
  have hbz := restartFourReducedBaseJet_realizesAt
    hda hqA hdz hqZ ha hz hqAne hza
  have hC := realizesAt_const restartFourC t
  have hnegC := realizesAt_const (-restartFourC) t
  have hCne : (const restartFourC).value ≠ 0 := by
    norm_num [RestartFourScalarJet.const, restartFourC]
  have hxane : (sub x a).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hxa
  have hbottom := hC.mul (hx.sub ha)
  have hbottomne : (mul (const restartFourC) (sub x a)).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul] using mul_ne_zero hCne hxane
  have hpxBx := (((hnegC.mul hda).div hqA hqAne).sub
    (hpX.mul hdx)).div hbottom hbottomne
  have hxzne : (sub x z).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hxz
  have hinner := (((hnegC.mul hbz).sub (hpxBx.mul hqZ)).div
    (hx.sub hz) hxzne).add hqZ
  apply ((realizesAt_const (4 : ℝ) t).mul hinner).congr_fun
  funext s
  rfl

theorem restartFourNumeratorPlusJet_realizesAt_of_cells
    {q a x z da dx dz : RestartFourScalarJet}
    {Q A X Z Da Dx Dz : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hx : x.RealizesAt X t) (hz : z.RealizesAt Z t)
    (hda : da.RealizesAt Da t) (hdx : dx.RealizesAt Dx t)
    (hdz : dz.RealizesAt Dz t)
    (hpa : restartFourPArithmeticValue a.value ≠ 0)
    (hqa : restartFourQArithmeticValue q.value a.value ≠ 0)
    (hxa : x.value ≠ a.value) (hza : z.value ≠ a.value)
    (hxz : x.value ≠ z.value) :
    (let kp := restartFourPScaledKernelJet a x z da dx dz
     let kq := restartFourQScaledKernelPlusJet q a x z da dx dz
     sub
       (sub (add (mul kp (restartFourQArithmeticJet q z))
          (mul (restartFourPArithmeticJet z) kq))
        (let px := restartFourPArithmeticJet x
         mul (const 4) (add (mul px px) (const restartFourC))))
       (mul (restartFourDirectNormalPlusJet q a x)
          (div (sub dz da) (sub z a)))).RealizesAt
      (fun s ↦
        let kp := restartFourPScaledKernelArithmetic
          (A s) (X s) (Z s) (Da s) (Dx s) (Dz s)
        let kq := restartFourQScaledKernelPlusArithmetic
          (Q s) (A s) (X s) (Z s) (Da s) (Dx s) (Dz s)
        kp * restartFourQArithmeticValue (Q s) (Z s) +
          restartFourPArithmeticValue (Z s) * kq -
          restartFourVCArithmetic (X s) -
          restartFourDirectNormalPlusArithmetic (Q s) (A s) (X s) *
            ((Dz s - Da s) / (Z s - A s))) t := by
  have hkp := restartFourPScaledKernelJet_realizesAt
    ha hx hz hda hdx hdz hpa hxa hza hxz
  have hkq := restartFourQScaledKernelPlusJet_realizesAt
    hq ha hx hz hda hdx hdz hqa hxa hza hxz
  have hqZ := restartFourQArithmeticJet_realizesAt hq hz
  have hpZ := restartFourPArithmeticJet_realizesAt hz
  have hpX := restartFourPArithmeticJet_realizesAt hx
  have hVC := (realizesAt_const (4 : ℝ) t).mul
    ((hpX.mul hpX).add (realizesAt_const restartFourC t))
  have hnormal := restartFourDirectNormalPlusJet_realizesAt
    hq ha hx hpa hqa hxa
  have hzane : (sub z a).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hza
  have hratio := (hdz.sub hda).div (hz.sub ha) hzane
  apply (((hkp.mul hqZ).add (hpZ.mul hkq)).sub hVC |>.sub
    (hnormal.mul hratio)).congr_fun
  funext s
  change
    (restartFourPScaledKernelArithmetic
          (A s) (X s) (Z s) (Da s) (Dx s) (Dz s) *
        restartFourQArithmeticValue (Q s) (Z s) +
      restartFourPArithmeticValue (Z s) *
        restartFourQScaledKernelPlusArithmetic
          (Q s) (A s) (X s) (Z s) (Da s) (Dx s) (Dz s) -
      4 * (restartFourPArithmeticValue (X s) *
        restartFourPArithmeticValue (X s) + restartFourC) -
      restartFourDirectNormalPlusArithmetic (Q s) (A s) (X s) *
        ((Dz s - Da s) / (Z s - A s))) = _
  rw [restartFourVCArithmetic, pow_two]

theorem restartFourNumeratorPlusJet_realizesAt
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
    (restartFourNumeratorPlusJet q a h0 h1 x z).RealizesAt
      (fun s ↦ restartFourNumeratorPlusArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X s) (Z s)) t := by
  have hda := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 ha hdena
  have hdx := restartFourDeltaPlusJet_realizesAt hh0 hh1 hx hdenx
  have hdz := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 hz hdenz
  simpa only [restartFourNumeratorPlusJet,
      restartFourNumeratorPlusArithmetic] using
    (restartFourNumeratorPlusJet_realizesAt_of_cells
      hq ha hx hz hda hdx hdz hpa hqa hxa hza hxz)

theorem restartFourResidualReducedJet_realizesAt
    {q a h0 h1 x0 x1 : RestartFourScalarJet}
    {Q A H0 H1 X0 X1 : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hh0 : h0.RealizesAt H0 t) (hh1 : h1.RealizesAt H1 t)
    (hx0 : x0.RealizesAt X0 t) (hx1 : x1.RealizesAt X1 t)
    (hdena : (a.value - h0.value) * (a.value - h1.value) ≠ 0)
    (hdenx0 : (x0.value - h0.value) * (x0.value - h1.value) ≠ 0)
    (hdenx1 : (x1.value - h0.value) * (x1.value - h1.value) ≠ 0)
    (hden0 : ((0 : ℝ) - h0.value) * ((0 : ℝ) - h1.value) ≠ 0)
    (hden1 : ((1 : ℝ) - h0.value) * ((1 : ℝ) - h1.value) ≠ 0)
    (hpa : restartFourPArithmeticValue a.value ≠ 0)
    (hqa : restartFourQArithmeticValue q.value a.value ≠ 0)
    (hx0a : x0.value ≠ a.value) (hx1a : x1.value ≠ a.value)
    (hzeroa : (0 : ℝ) ≠ a.value) (honea : (1 : ℝ) ≠ a.value)
    (hx0zero : x0.value ≠ 0) (hx0one : x0.value ≠ 1)
    (hx1zero : x1.value ≠ 0) (hx1one : x1.value ≠ 1)
    (hd0ne : restartFourDeltaQuotientArithmetic
      q.value h0.value h1.value 0 ≠ 0)
    (hd1ne : restartFourDeltaQuotientArithmetic
      q.value h0.value h1.value 1 ≠ 0) :
    (restartFourResidualReducedJet q a h0 h1 x0 x1).RealizesAt
      (fun s ↦ restartFourResidualReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)) t := by
  let zero : RestartFourScalarJet := const 0
  let one : RestartFourScalarJet := const 1
  have hzero : zero.RealizesAt (fun _ : ℝ ↦ 0) t := realizesAt_const 0 t
  have hone : one.RealizesAt (fun _ : ℝ ↦ 1) t := realizesAt_const 1 t
  have hd0 := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 hzero hden0
  have hd1 := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 hone hden1
  have hdx0 := restartFourDeltaPlusJet_realizesAt hh0 hh1 hx0 hdenx0
  have hdx1 := restartFourDeltaPlusJet_realizesAt hh0 hh1 hx1 hdenx1
  have hnormal0 := restartFourDirectNormalPlusJet_realizesAt
    hq ha hx0 hpa hqa hx0a
  have hnormal1 := restartFourDirectNormalPlusJet_realizesAt
    hq ha hx1 hpa hqa hx1a
  have hn00 := restartFourNumeratorPlusJet_realizesAt
    hq ha hh0 hh1 hx0 hzero hdena hdenx0 hden0
      hpa hqa hx0a hzeroa hx0zero
  have hn01 := restartFourNumeratorPlusJet_realizesAt
    hq ha hh0 hh1 hx0 hone hdena hdenx0 hden1
      hpa hqa hx0a honea hx0one
  have hn10 := restartFourNumeratorPlusJet_realizesAt
    hq ha hh0 hh1 hx1 hzero hdena hdenx1 hden0
      hpa hqa hx1a hzeroa hx1zero
  have hn11 := restartFourNumeratorPlusJet_realizesAt
    hq ha hh0 hh1 hx1 hone hdena hdenx1 hden1
      hpa hqa hx1a honea hx1one
  have hd0value :
      (restartFourDeltaQuotientJet q h0 h1 zero).value ≠ 0 := by
    simpa only [restartFourDeltaQuotientJet_value, zero,
      RestartFourScalarJet.const] using hd0ne
  have hd1value :
      (restartFourDeltaQuotientJet q h0 h1 one).value ≠ 0 := by
    simpa only [restartFourDeltaQuotientJet_value, one,
      RestartFourScalarJet.const] using hd1ne
  change (restartFourResidualScalarCellsJet x0 x1
    (restartFourDeltaQuotientJet q h0 h1 zero)
    (restartFourDeltaQuotientJet q h0 h1 one)
    (restartFourDeltaPlusJet h0 h1 x0)
    (restartFourDeltaPlusJet h0 h1 x1)
    (restartFourDirectNormalPlusJet q a x0)
    (restartFourDirectNormalPlusJet q a x1)
    (restartFourNumeratorPlusJet q a h0 h1 x0 zero)
    (restartFourNumeratorPlusJet q a h0 h1 x0 one)
    (restartFourNumeratorPlusJet q a h0 h1 x1 zero)
    (restartFourNumeratorPlusJet q a h0 h1 x1 one)).RealizesAt _ t
  have hcells := restartFourResidualScalarCellsJet_realizesAt
    hx0 hx1 hd0 hd1 hdx0 hdx1 hnormal0 hnormal1
    hn00 hn01 hn10 hn11 hd0value hd1value
  apply hcells.congr_fun
  funext s
  exact (restartFourResidualReducedArithmetic_eq_scalarCells
    (Q s) (A s) (H0 s) (H1 s) (X0 s) (X1 s)).symm

theorem restartFourCriticalResidual_fixedAlphaQ_hasDerivAt
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) :
    HasDerivAt (fun t ↦ restartFourCriticalResidual t a)
      (restartFourCriticalResidualFixedAlphaQDerivArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1)) q := by
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  let x1 := restartFourExternalScalar q 1
  let jq : RestartFourScalarJet := ⟨q, 1⟩
  let ja : RestartFourScalarJet := ⟨a, 0⟩
  let jh0 : RestartFourScalarJet :=
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
  let jh1 : RestartFourScalarJet :=
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
  let jx0 : RestartFourScalarJet :=
    ⟨x0, restartFourPlusRootQDerivArithmetic x0⟩
  let jx1 : RestartFourScalarJet :=
    ⟨x1, restartFourPlusRootQDerivArithmetic x1⟩
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx0 := restartFourCritical_externalZero_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hjq : jq.RealizesAt id q := by
    simpa [jq] using realizesAt_mk (hasDerivAt_id q)
  have hja : ja.RealizesAt (fun _ : ℝ ↦ a) q := by
    constructor
    · simpa [ja] using hasDerivAt_const (x := q) a
    · rfl
  have hjh0 : jh0.RealizesAt
      (fun t ↦ restartFourMinusRootBranch t 2) q := by
    simpa [jh0, h0] using
      realizesAt_mk (restartFourMinusRootBranch_hasDerivAt hq 2)
  have hjh1 : jh1.RealizesAt
      (fun t ↦ restartFourMinusRootBranch t 5) q := by
    simpa [jh1, h1] using
      realizesAt_mk (restartFourMinusRootBranch_hasDerivAt hq 5)
  have hjx0 : jx0.RealizesAt
      (fun t ↦ restartFourExternalScalar t 0) q := by
    simpa [jx0, x0, restartFourExternalScalar] using
      realizesAt_mk (restartFourPlusRootBranch_hasDerivAt hq
        (restartFourExternalIndex 0))
  have hjx1 : jx1.RealizesAt
      (fun t ↦ restartFourExternalScalar t 1) q := by
    simpa [jx1, x1, restartFourExternalScalar] using
      realizesAt_mk (restartFourPlusRootBranch_hasDerivAt hq
        (restartFourExternalIndex 1))
  have hdena : (a - h0) * (a - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num [restartFourAlphaInterval] at ha hh0 hh1 ⊢ <;> linarith
  have hdenx0 : (x0 - h0) * (x0 - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num at hx0 hh0 hh1 ⊢ <;> linarith
  have hdenx1 : (x1 - h0) * (x1 - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num at hx1 hh0 hh1 ⊢ <;> linarith
  have hden0 : ((0 : ℝ) - h0) * ((0 : ℝ) - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num at hh0 hh1 ⊢ <;> linarith
  have hden1 : ((1 : ℝ) - h0) * ((1 : ℝ) - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num at hh0 hh1 ⊢ <;> linarith
  have hpa := restartFourPArithmetic_alpha_ne_zero ha
  have hqa := restartFourQArithmetic_alpha_ne_zero hq ha
  have hx0a : x0 ≠ a := by
    simpa [x0] using restartFourExternalScalar_ne_alpha hq ha 0
  have hx1a : x1 ≠ a := by
    simpa [x1] using restartFourExternalScalar_ne_alpha hq ha 1
  have hzeroa : (0 : ℝ) ≠ a := by
    norm_num [restartFourAlphaInterval] at ha ⊢
    linarith
  have honea : (1 : ℝ) ≠ a := by
    norm_num [restartFourAlphaInterval] at ha ⊢
    linarith
  have hx0zero : x0 ≠ 0 := by
    norm_num at hx0 ⊢
    linarith
  have hx0one : x0 ≠ 1 := by
    norm_num at hx0 ⊢
    linarith
  have hx1zero : x1 ≠ 0 := by
    norm_num at hx1 ⊢
    linarith
  have hx1one : x1 ≠ 1 := by
    norm_num at hx1 ⊢
    linarith
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have hd0ne : restartFourDeltaQuotientArithmetic q h0 h1 0 ≠ 0 := by
    have hd0 := restartFourCritical_alphaDeriv_d0_raw q hq' h0 hh0 h1 hh1
    intro hz
    rw [hz] at hd0
    norm_num at hd0
  have hd1ne : restartFourDeltaQuotientArithmetic q h0 h1 1 ≠ 0 := by
    have hd1 := restartFourCritical_alphaDeriv_d1_raw q hq' h0 hh0 h1 hh1
    intro hz
    rw [hz] at hd1
    norm_num at hd1
  have hj := restartFourResidualReducedJet_realizesAt
    hjq hja hjh0 hjh1 hjx0 hjx1 hdena hdenx0 hdenx1 hden0 hden1
    hpa hqa hx0a hx1a hzeroa honea hx0zero hx0one hx1zero hx1one
    hd0ne hd1ne
  have hred : HasDerivAt
      (fun t ↦ restartFourResidualReducedArithmetic t a
        (restartFourMinusRootBranch t 2)
        (restartFourMinusRootBranch t 5)
        (restartFourExternalScalar t 0)
        (restartFourExternalScalar t 1))
      (restartFourCriticalResidualFixedAlphaQDerivArithmetic q a h0 h1 x0 x1) q := by
    simpa [restartFourCriticalResidualFixedAlphaQDerivArithmetic,
      jq, ja, jh0, jh1, jx0, jx1, h0, h1, x0, x1] using hj.1
  have hactualWithin : HasDerivWithinAt
      (fun t ↦ restartFourCriticalResidual t a)
      (restartFourCriticalResidualFixedAlphaQDerivArithmetic q a h0 h1 x0 x1)
      restartFourQInterval q := by
    refine hred.hasDerivWithinAt.congr_of_mem ?_ hq
    intro t ht
    rw [restartFourCriticalResidual_eq_plusArithmetic ht ha,
      restartFourResidualPlus_eq_reducedArithmetic]
  have hactual : HasDerivAt (fun t ↦ restartFourCriticalResidual t a)
      (deriv (fun t ↦ restartFourCriticalResidual t a) q) q := by
    have hp : AnalyticAt ℝ (fun t : ℝ ↦ (t, a)) q :=
      analyticAt_id.prod analyticAt_const
    have hf := restartFourCriticalResidual_analyticOnNhd (q, a) ⟨hq, ha⟩
    have hcomp : AnalyticAt ℝ
        ((fun qa : ℝ × ℝ ↦ restartFourCriticalResidual qa.1 qa.2) ∘
          (fun t : ℝ ↦ (t, a))) q :=
      AnalyticAt.comp (g := fun qa : ℝ × ℝ ↦
        restartFourCriticalResidual qa.1 qa.2)
        (f := fun t : ℝ ↦ (t, a)) hf hp
    change AnalyticAt ℝ (fun t : ℝ ↦ restartFourCriticalResidual t a) q at hcomp
    exact hcomp.differentiableAt.hasDerivAt
  have hud : UniqueDiffOn ℝ restartFourQInterval := by
    change UniqueDiffOn ℝ (Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    exact uniqueDiffOn_Icc (by norm_num)
  have hlinear := hud.eq hq hactual.hasDerivWithinAt hactualWithin
  have heq : deriv (fun t ↦ restartFourCriticalResidual t a) q =
      restartFourCriticalResidualFixedAlphaQDerivArithmetic q a h0 h1 x0 x1 := by
    have := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hlinear
    simpa using this
  simpa [h0, h1, x0, x1] using hactual.congr_deriv heq

theorem restartFourCriticalResidual_fixedAlphaQ_deriv_eq
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) :
    deriv (fun t ↦ restartFourCriticalResidual t a) q =
      restartFourCriticalResidualFixedAlphaQDerivArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1) := by
  exact (restartFourCriticalResidual_fixedAlphaQ_hasDerivAt hq ha).deriv

end

end ProofProject
