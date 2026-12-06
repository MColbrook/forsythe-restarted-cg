module

public import ProofProject.RestartFourSpectralAlphaBranchSecondJet
public import ProofProject.RestartFourSpectralCellJetAssembly

@[expose] public section


/-!
# Exact total derivatives of the restart-four spectral cells

This file puts the critical alpha branch and all four moving roots into the
fifteen-cell jet from `RestartFourSpectralCellJetAssembly`.  The resulting
trace, discriminant, and Hopf slopes are explicit rational arithmetic
expressions, suitable for a final interval certificate.
-/

namespace ProofProject

noncomputable section

open Filter Set
open RestartFourScalarJet

theorem restartFourTangentRatePlusJet_realizesAt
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
    (restartFourTangentRatePlusJet q a h0 h1 x y dy).RealizesAt
      (fun s ↦ restartFourTangentRatePlusArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X s) (Y s) (DY s)) t := by
  let zero : RestartFourScalarJet := const 0
  let one : RestartFourScalarJet := const 1
  have hzero : zero.RealizesAt (fun _ : ℝ ↦ 0) t := realizesAt_const 0 t
  have hone : one.RealizesAt (fun _ : ℝ ↦ 1) t := realizesAt_const 1 t
  have hd0 := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 hzero hden0
  have hd1 := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 hone hden1
  have hn0 := restartFourNumeratorPlusJet_realizesAt
    hq ha hh0 hh1 hx hzero hdena hdenx hden0 hpa hqa hxa hzeroa hxzero
  have hn1 := restartFourNumeratorPlusJet_realizesAt
    hq ha hh0 hh1 hx hone hdena hdenx hden1 hpa hqa hxa honea hxone
  have hd0value : (restartFourDeltaQuotientJet q h0 h1 zero).value ≠ 0 := by
    simpa only [restartFourDeltaQuotientJet_value, zero,
      RestartFourScalarJet.const] using hd0ne
  have hd1value : (restartFourDeltaQuotientJet q h0 h1 one).value ≠ 0 := by
    simpa only [restartFourDeltaQuotientJet_value, one,
      RestartFourScalarJet.const] using hd1ne
  have hv0 := hn0.div hd0 hd0value
  have hv1 := hn1.div hd1 hd1value
  have hlin := restartFourEndpointLinearJet_realizesAt hv0 hv1 hy
  have hvc : (restartFourVCJet x).RealizesAt
      (fun s ↦ restartFourVCArithmetic (X s)) t := by
    have hp := restartFourPArithmeticJet_realizesAt hx
    apply ((realizesAt_const (4 : ℝ) t).mul
      ((hp.mul hp).add (realizesAt_const restartFourC t))).congr_fun
    funext s
    simp only [restartFourVCArithmetic, pow_two]
    rfl
  apply ((realizesAt_const (-2 / restartFourC) t).mul
    ((hdy.mul hlin).add ((realizesAt_const (2 : ℝ) t).mul hvc))).congr_fun
  funext s
  rfl

def restartFourKappaReducedJet
    (q a h0 h1 : RestartFourScalarJet) : RestartFourScalarJet :=
  div (mul (const 2) (restartFourDeltaQuotientJet q h0 h1 a))
    (const restartFourC)

def restartFourEllReducedJet
    (q a h0 h1 x : RestartFourScalarJet) : RestartFourScalarJet :=
  div
    (mul (const (-2 / restartFourC))
      (sub (restartFourDeltaPlusJet h0 h1 x)
        (restartFourDeltaQuotientJet q h0 h1 a)))
    (sub x a)

@[simp] theorem restartFourKappaReducedJet_value
    (q a h0 h1 : RestartFourScalarJet) :
    (restartFourKappaReducedJet q a h0 h1).value =
      restartFourKappaReducedArithmetic q.value a.value h0.value h1.value := by
  rfl

@[simp] theorem restartFourEllReducedJet_value
    (q a h0 h1 x : RestartFourScalarJet) :
    (restartFourEllReducedJet q a h0 h1 x).value =
      restartFourEllReducedArithmetic q.value a.value h0.value h1.value
        x.value := by
  rfl

theorem restartFourKappaReducedJet_realizesAt
    {q a h0 h1 : RestartFourScalarJet}
    {Q A H0 H1 : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hh0 : h0.RealizesAt H0 t) (hh1 : h1.RealizesAt H1 t)
    (hdena : (a.value - h0.value) * (a.value - h1.value) ≠ 0) :
    (restartFourKappaReducedJet q a h0 h1).RealizesAt
      (fun s ↦ restartFourKappaReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s)) t := by
  have hd := restartFourDeltaQuotientJet_realizesAt hq hh0 hh1 ha hdena
  have hCne : (const restartFourC).value ≠ 0 := by
    norm_num [const, restartFourC]
  exact (((realizesAt_const (2 : ℝ) t).mul hd).div
    (realizesAt_const restartFourC t) hCne).congr_fun (by funext s; rfl)

theorem restartFourEllReducedJet_realizesAt
    {q a h0 h1 x : RestartFourScalarJet}
    {Q A H0 H1 X : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hh0 : h0.RealizesAt H0 t) (hh1 : h1.RealizesAt H1 t)
    (hx : x.RealizesAt X t)
    (hdena : (a.value - h0.value) * (a.value - h1.value) ≠ 0)
    (hdenx : (x.value - h0.value) * (x.value - h1.value) ≠ 0)
    (hxa : x.value ≠ a.value) :
    (restartFourEllReducedJet q a h0 h1 x).RealizesAt
      (fun s ↦ restartFourEllReducedArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X s)) t := by
  have hdx := restartFourDeltaPlusJet_realizesAt hh0 hh1 hx hdenx
  have hda := restartFourDeltaQuotientJet_realizesAt hq hh0 hh1 ha hdena
  have hxane : (sub x a).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hxa
  exact (((realizesAt_const (-2 / restartFourC) t).mul (hdx.sub hda)).div
    (hx.sub ha) hxane).congr_fun (by funext s; rfl)

/-- The reduced values of all fifteen cells.  Slopes are irrelevant here;
they are set to zero so this can serve as the function realized by a jet. -/
def restartFourSpectralReducedCellValues
    (q a h0 h1 x0 x1 : ℝ) : RestartFourSpectralCellJets :=
  let dy0 := restartFourDeltaPlusArithmetic h0 h1 x0
  let dy1 := restartFourDeltaPlusArithmetic h0 h1 x1
  { n0 := ⟨restartFourDirectNormalPlusArithmetic q a x0, 0⟩
    n1 := ⟨restartFourDirectNormalPlusArithmetic q a x1, 0⟩
    dn0 := ⟨restartFourDirectNormalPlusAlphaDeriv q a x0, 0⟩
    dn1 := ⟨restartFourDirectNormalPlusAlphaDeriv q a x1, 0⟩
    t00 := ⟨restartFourTangentRatePlusArithmetic q a h0 h1 x0 x0 dy0, 0⟩
    t01 := ⟨restartFourTangentRatePlusArithmetic q a h0 h1 x1 x0 dy0, 0⟩
    t10 := ⟨restartFourTangentRatePlusArithmetic q a h0 h1 x0 x1 dy1, 0⟩
    t11 := ⟨restartFourTangentRatePlusArithmetic q a h0 h1 x1 x1 dy1, 0⟩
    ta00 := ⟨restartFourTangentRatePlusAlphaDerivArithmetic
      q a h0 h1 x0 x0 dy0, 0⟩
    ta01 := ⟨restartFourTangentRatePlusAlphaDerivArithmetic
      q a h0 h1 x1 x0 dy0, 0⟩
    ta10 := ⟨restartFourTangentRatePlusAlphaDerivArithmetic
      q a h0 h1 x0 x1 dy1, 0⟩
    ta11 := ⟨restartFourTangentRatePlusAlphaDerivArithmetic
      q a h0 h1 x1 x1 dy1, 0⟩
    kappa := ⟨restartFourKappaReducedArithmetic q a h0 h1, 0⟩
    ell0 := ⟨restartFourEllReducedArithmetic q a h0 h1 x0, 0⟩
    ell1 := ⟨restartFourEllReducedArithmetic q a h0 h1 x1, 0⟩ }

/-- The complete explicit first jet at a point of the critical branch. -/
def restartFourCriticalSpectralCellJets
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) :
    RestartFourSpectralCellJets :=
  let jq : RestartFourScalarJet := ⟨q, 1⟩
  let ja : RestartFourScalarJet :=
    ⟨restartFourCriticalAlpha hb q, deriv (restartFourCriticalAlpha hb) q⟩
  let jh0 : RestartFourScalarJet :=
    let h0 := restartFourMinusRootBranch q 2
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
  let jh1 : RestartFourScalarJet :=
    let h1 := restartFourMinusRootBranch q 5
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
  let jx0 : RestartFourScalarJet :=
    let x0 := restartFourExternalScalar q 0
    ⟨x0, restartFourPlusRootQDerivArithmetic x0⟩
  let jx1 : RestartFourScalarJet :=
    let x1 := restartFourExternalScalar q 1
    ⟨x1, restartFourPlusRootQDerivArithmetic x1⟩
  let jdy0 := restartFourDeltaPlusJet jh0 jh1 jx0
  let jdy1 := restartFourDeltaPlusJet jh0 jh1 jx1
  { n0 := restartFourDirectNormalPlusJet jq ja jx0
    n1 := restartFourDirectNormalPlusJet jq ja jx1
    dn0 := restartFourDirectNormalPlusAlphaDerivJet jq ja jx0
    dn1 := restartFourDirectNormalPlusAlphaDerivJet jq ja jx1
    t00 := restartFourTangentRatePlusJet jq ja jh0 jh1 jx0 jx0 jdy0
    t01 := restartFourTangentRatePlusJet jq ja jh0 jh1 jx1 jx0 jdy0
    t10 := restartFourTangentRatePlusJet jq ja jh0 jh1 jx0 jx1 jdy1
    t11 := restartFourTangentRatePlusJet jq ja jh0 jh1 jx1 jx1 jdy1
    ta00 := restartFourTangentRatePlusAlphaDerivJet jq ja jh0 jh1 jx0 jx0 jdy0
    ta01 := restartFourTangentRatePlusAlphaDerivJet jq ja jh0 jh1 jx1 jx0 jdy0
    ta10 := restartFourTangentRatePlusAlphaDerivJet jq ja jh0 jh1 jx0 jx1 jdy1
    ta11 := restartFourTangentRatePlusAlphaDerivJet jq ja jh0 jh1 jx1 jx1 jdy1
    kappa := restartFourKappaReducedJet jq ja jh0 jh1
    ell0 := restartFourEllReducedJet jq ja jh0 jh1 jx0
    ell1 := restartFourEllReducedJet jq ja jh0 jh1 jx1 }

def restartFourTraceCriticalBranchDerivArithmetic
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) : ℝ :=
  (restartFourCriticalSpectralCellJets hb q).trace.slope

def restartFourConstantCriticalBranchDerivArithmetic
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) : ℝ :=
  (restartFourCriticalSpectralCellJets hb q).constant.slope

def restartFourDiscriminantCriticalBranchDerivArithmetic
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) : ℝ :=
  (restartFourCriticalSpectralCellJets hb q).discriminant.slope

def restartFourHopfCriticalBranchDerivArithmetic
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) : ℝ :=
  (restartFourCriticalSpectralCellJets hb q).hopf.slope

set_option maxHeartbeats 2000000 in
theorem restartFourCriticalSpectralCellJets_realizesAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    (restartFourCriticalSpectralCellJets hb q).RealizesAt
      (fun t ↦ restartFourSpectralReducedCellValues t
        (restartFourCriticalAlpha hb t)
        (restartFourMinusRootBranch t 2)
        (restartFourMinusRootBranch t 5)
        (restartFourExternalScalar t 0)
        (restartFourExternalScalar t 1)) q := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  let x1 := restartFourExternalScalar q 1
  let jq : RestartFourScalarJet := ⟨q, 1⟩
  let ja : RestartFourScalarJet :=
    ⟨a, deriv (restartFourCriticalAlpha hb) q⟩
  let jh0 : RestartFourScalarJet :=
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
  let jh1 : RestartFourScalarJet :=
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
  let jx0 : RestartFourScalarJet :=
    ⟨x0, restartFourPlusRootQDerivArithmetic x0⟩
  let jx1 : RestartFourScalarJet :=
    ⟨x1, restartFourPlusRootQDerivArithmetic x1⟩
  let jdy0 := restartFourDeltaPlusJet jh0 jh1 jx0
  let jdy1 := restartFourDeltaPlusJet jh0 jh1 jx1
  have haClosed : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx0 := restartFourCritical_externalZero_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hjq : jq.RealizesAt id q := by
    simpa [jq] using realizesAt_mk (hasDerivAt_id q)
  have hja : ja.RealizesAt (restartFourCriticalAlpha hb) q := by
    exact realizesAt_mk
      ((restartFourCriticalAlpha_analyticOnNhd hb q hq).differentiableAt.hasDerivAt)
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
      norm_num [restartFourAlphaInterval] at haClosed hh0 hh1 ⊢ <;> linarith
  have hdenx0 : (x0 - h0) * (x0 - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num [x0] at hx0 hh0 hh1 ⊢ <;> linarith
  have hdenx1 : (x1 - h0) * (x1 - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num [x1] at hx1 hh0 hh1 ⊢ <;> linarith
  have hden0 : ((0 : ℝ) - h0) * ((0 : ℝ) - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num at hh0 hh1 ⊢ <;> linarith
  have hden1 : ((1 : ℝ) - h0) * ((1 : ℝ) - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num at hh0 hh1 ⊢ <;> linarith
  have hpa := restartFourPArithmetic_alpha_ne_zero haClosed
  have hqa := restartFourQArithmetic_alpha_ne_zero hq haClosed
  have hx0a : x0 ≠ a := by
    simpa [x0, a] using restartFourExternalScalar_ne_alpha hq haClosed 0
  have hx1a : x1 ≠ a := by
    simpa [x1, a] using restartFourExternalScalar_ne_alpha hq haClosed 1
  have hzeroa : (0 : ℝ) ≠ a := by
    norm_num [restartFourAlphaInterval] at haClosed ⊢
    linarith
  have honea : (1 : ℝ) ≠ a := by
    norm_num [restartFourAlphaInterval] at haClosed ⊢
    linarith
  have hx0zero : x0 ≠ 0 := by
    norm_num [x0] at hx0 ⊢
    linarith
  have hx0one : x0 ≠ 1 := by
    norm_num [x0] at hx0 ⊢
    linarith
  have hx1zero : x1 ≠ 0 := by
    norm_num [x1] at hx1 ⊢
    linarith
  have hx1one : x1 ≠ 1 := by
    norm_num [x1] at hx1 ⊢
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
  have hjdy0 := restartFourDeltaPlusJet_realizesAt hjh0 hjh1 hjx0 hdenx0
  have hjdy1 := restartFourDeltaPlusJet_realizesAt hjh0 hjh1 hjx1 hdenx1
  have hn0 := restartFourDirectNormalPlusJet_realizesAt
    hjq hja hjx0 hpa hqa hx0a
  have hn1 := restartFourDirectNormalPlusJet_realizesAt
    hjq hja hjx1 hpa hqa hx1a
  have hdn0 := restartFourDirectNormalPlusAlphaDerivJet_realizesAt
    hjq hja hjx0 hpa hqa hx0a
  have hdn1 := restartFourDirectNormalPlusAlphaDerivJet_realizesAt
    hjq hja hjx1 hpa hqa hx1a
  have ht00 := restartFourTangentRatePlusJet_realizesAt
    hjq hja hjh0 hjh1 hjx0 hjx0 hjdy0 hdena hdenx0 hden0 hden1
      hpa hqa hx0a hzeroa honea hx0zero hx0one hd0ne hd1ne
  have ht01 := restartFourTangentRatePlusJet_realizesAt
    hjq hja hjh0 hjh1 hjx1 hjx0 hjdy0 hdena hdenx1 hden0 hden1
      hpa hqa hx1a hzeroa honea hx1zero hx1one hd0ne hd1ne
  have ht10 := restartFourTangentRatePlusJet_realizesAt
    hjq hja hjh0 hjh1 hjx0 hjx1 hjdy1 hdena hdenx0 hden0 hden1
      hpa hqa hx0a hzeroa honea hx0zero hx0one hd0ne hd1ne
  have ht11 := restartFourTangentRatePlusJet_realizesAt
    hjq hja hjh0 hjh1 hjx1 hjx1 hjdy1 hdena hdenx1 hden0 hden1
      hpa hqa hx1a hzeroa honea hx1zero hx1one hd0ne hd1ne
  have hta00 := restartFourTangentRatePlusAlphaDerivJet_realizesAt
    hjq hja hjh0 hjh1 hjx0 hjx0 hjdy0 hdena hdenx0 hden0 hden1
      hpa hqa hx0a hzeroa honea hx0zero hx0one hd0ne hd1ne
  have hta01 := restartFourTangentRatePlusAlphaDerivJet_realizesAt
    hjq hja hjh0 hjh1 hjx1 hjx0 hjdy0 hdena hdenx1 hden0 hden1
      hpa hqa hx1a hzeroa honea hx1zero hx1one hd0ne hd1ne
  have hta10 := restartFourTangentRatePlusAlphaDerivJet_realizesAt
    hjq hja hjh0 hjh1 hjx0 hjx1 hjdy1 hdena hdenx0 hden0 hden1
      hpa hqa hx0a hzeroa honea hx0zero hx0one hd0ne hd1ne
  have hta11 := restartFourTangentRatePlusAlphaDerivJet_realizesAt
    hjq hja hjh0 hjh1 hjx1 hjx1 hjdy1 hdena hdenx1 hden0 hden1
      hpa hqa hx1a hzeroa honea hx1zero hx1one hd0ne hd1ne
  have hkappa := restartFourKappaReducedJet_realizesAt
    hjq hja hjh0 hjh1 hdena
  have hell0 := restartFourEllReducedJet_realizesAt
    hjq hja hjh0 hjh1 hjx0 hdena hdenx0 hx0a
  have hell1 := restartFourEllReducedJet_realizesAt
    hjq hja hjh0 hjh1 hjx1 hdena hdenx1 hx1a
  refine
    { n0 := ?_, n1 := ?_, dn0 := ?_, dn1 := ?_
      t00 := ?_, t01 := ?_, t10 := ?_, t11 := ?_
      ta00 := ?_, ta01 := ?_, ta10 := ?_, ta11 := ?_
      kappa := ?_, ell0 := ?_, ell1 := ?_ }
  all_goals
    first
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using hn0
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using hn1
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using hdn0
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using hdn1
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using ht00
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using ht01
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using ht10
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using ht11
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using hta00
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using hta01
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using hta10
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using hta11
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using hkappa
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using hell0
    | simpa [restartFourCriticalSpectralCellJets,
        restartFourSpectralReducedCellValues, jq, ja, jh0, jh1, jx0, jx1,
        jdy0, jdy1, a, h0, h1, x0, x1, id] using hell1

theorem restartFourCriticalSpectralCellJets_denominator_ne
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    (restartFourCriticalSpectralCellJets hb q).denominator.value ≠ 0 := by
  have ha := (restartFourCriticalAlpha_spec hb hq).1
  have hrate := restartFourCritical_rateZero_certified q hq
    (restartFourCriticalAlpha hb q) ha
  have hratePlus : 0 < restartFourDirectionalRatePlusArithmetic q
      (restartFourCriticalAlpha hb q)
      (restartFourMinusRootBranch q 2)
      (restartFourMinusRootBranch q 5)
      (restartFourExternalScalar q 0)
      (restartFourExternalScalar q 1)
      (restartFourExternalScalar q 0)
      (restartFourDeltaPlusArithmetic
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)) := by
    rw [restartFourCriticalDirectionalRate_eq_plusArithmetic hq ha] at hrate
    exact hrate
  apply ne_of_gt
  simpa [restartFourCriticalSpectralCellJets,
    RestartFourSpectralCellJets.denominator,
    restartFourDirectionalRatePlusArithmetic,
    restartFourDirectNormalPlusJet_value,
    restartFourTangentRatePlusJet_value,
    restartFourDeltaPlusJet_value,
    RestartFourScalarJet.mul, RestartFourScalarJet.sub] using hratePlus

set_option maxHeartbeats 1000000 in
theorem restartFourTraceReducedCriticalBranch_hasDerivAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    HasDerivAt
      (fun t ↦ restartFourTraceReducedArithmetic t
        (restartFourCriticalAlpha hb t)
        (restartFourMinusRootBranch t 2)
        (restartFourMinusRootBranch t 5)
        (restartFourExternalScalar t 0)
        (restartFourExternalScalar t 1))
      (restartFourTraceCriticalBranchDerivArithmetic hb q) q := by
  have hc := restartFourCriticalSpectralCellJets_realizesAt hb hq
  have ht := (hc.trace
    (restartFourCriticalSpectralCellJets_denominator_ne hb hq)).1
  refine (ht.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    exact (restartFourTraceReduced_eq_spectralCells t
      (restartFourCriticalAlpha hb t)
      (restartFourMinusRootBranch t 2)
      (restartFourMinusRootBranch t 5)
      (restartFourExternalScalar t 0)
      (restartFourExternalScalar t 1)).symm
  · rfl

set_option maxHeartbeats 1000000 in
theorem restartFourConstantReducedCriticalBranch_hasDerivAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    HasDerivAt
      (fun t ↦ restartFourConstantReducedArithmetic t
        (restartFourCriticalAlpha hb t)
        (restartFourMinusRootBranch t 2)
        (restartFourMinusRootBranch t 5)
        (restartFourExternalScalar t 0)
        (restartFourExternalScalar t 1))
      (restartFourConstantCriticalBranchDerivArithmetic hb q) q := by
  have hc := restartFourCriticalSpectralCellJets_realizesAt hb hq
  have ht := (hc.constant
    (restartFourCriticalSpectralCellJets_denominator_ne hb hq)).1
  refine (ht.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    exact (restartFourConstantReduced_eq_spectralCells t
      (restartFourCriticalAlpha hb t)
      (restartFourMinusRootBranch t 2)
      (restartFourMinusRootBranch t 5)
      (restartFourExternalScalar t 0)
      (restartFourExternalScalar t 1)).symm
  · rfl

set_option maxHeartbeats 1000000 in
theorem restartFourDiscriminantReducedCriticalBranch_hasDerivAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    HasDerivAt
      (fun t ↦ restartFourDiscriminantReducedArithmetic t
        (restartFourCriticalAlpha hb t)
        (restartFourMinusRootBranch t 2)
        (restartFourMinusRootBranch t 5)
        (restartFourExternalScalar t 0)
        (restartFourExternalScalar t 1))
      (restartFourDiscriminantCriticalBranchDerivArithmetic hb q) q := by
  have hc := restartFourCriticalSpectralCellJets_realizesAt hb hq
  have ht := (hc.discriminant
    (restartFourCriticalSpectralCellJets_denominator_ne hb hq)).1
  refine (ht.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    exact (restartFourDiscriminantReduced_eq_spectralCells t
      (restartFourCriticalAlpha hb t)
      (restartFourMinusRootBranch t 2)
      (restartFourMinusRootBranch t 5)
      (restartFourExternalScalar t 0)
      (restartFourExternalScalar t 1)).symm
  · rfl

set_option maxHeartbeats 1000000 in
theorem restartFourHopfReducedCriticalBranch_hasDerivAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    HasDerivAt
      (fun t ↦ restartFourHopfReducedArithmetic t
        (restartFourCriticalAlpha hb t)
        (restartFourMinusRootBranch t 2)
        (restartFourMinusRootBranch t 5)
        (restartFourExternalScalar t 0)
        (restartFourExternalScalar t 1))
      (restartFourHopfCriticalBranchDerivArithmetic hb q) q := by
  have hc := restartFourCriticalSpectralCellJets_realizesAt hb hq
  have ht := (hc.hopf
    (restartFourCriticalSpectralCellJets_denominator_ne hb hq)).1
  refine (ht.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    exact (restartFourHopfReduced_eq_spectralCells t
      (restartFourCriticalAlpha hb t)
      (restartFourMinusRootBranch t 2)
      (restartFourMinusRootBranch t 5)
      (restartFourExternalScalar t 0)
      (restartFourExternalScalar t 1)).symm
  · rfl

end

end ProofProject
