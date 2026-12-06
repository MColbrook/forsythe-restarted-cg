module

public import ProofProject.RestartFourSpectralAlphaSlopeRate11
public import ProofProject.RestartFourSpectralDerivativeAssembly

@[expose] public section


/-!
# Total slopes of the four tangent-alpha cells

This module connects the cancellation-preserving scalar certificates to the
four `ta` jets in the spectral derivative assembly.  The exact connection is
made by derivative uniqueness on the specified `q` interval.
-/

namespace ProofProject

noncomputable section

open Filter Set
open RestartFourScalarJet

private lemma restartFourDeltaSyntheticZDeriv_eq_quotientAlphaDeriv
    {q z : ℝ} (hq : q ∈ restartFourQInterval)
    (hz : (z - restartFourMinusRootBranch q 2) *
        (z - restartFourMinusRootBranch q 5) ≠ 0) :
    restartFourDeltaSyntheticZDerivArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) z =
      restartFourDeltaQuotientAlphaDeriv q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) z := by
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  have hz0 : z ≠ h0 := by
    intro h
    rw [h, sub_self, zero_mul] at hz
    exact hz rfl
  have hz1 : z ≠ h1 := by
    intro h
    rw [h, sub_self, mul_zero] at hz
    exact hz rfl
  have hs := restartFourDeltaSynthetic_hasDerivAt q h0 h1 z
  have hq' : HasDerivAt
      (fun w ↦ restartFourDeltaQuotientArithmetic q h0 h1 w)
      (restartFourDeltaQuotientAlphaDeriv q h0 h1 z) z := by
    have hp := restartFourPArithmeticValue_hasDerivAt z
    have hQ := restartFourQArithmeticValue_hasDerivAt q z
    have hn := (hp.mul hQ).sub_const restartFourC
    have hd0 := (hasDerivAt_id z).sub_const h0
    have hd1 := (hasDerivAt_id z).sub_const h1
    have hd := hd0.mul hd1
    have hquot := hn.div hd hz
    have hquot' := hquot.congr_of_eventuallyEq
      (show (fun w ↦
          (restartFourPArithmeticValue w *
              restartFourQArithmeticValue q w - restartFourC) /
            ((w - h0) * (w - h1))) =ᶠ[nhds z]
        ((fun w ↦ restartFourPArithmeticValue w *
              restartFourQArithmeticValue q w - restartFourC) /
          ((fun w ↦ w - h0) * (fun w ↦ w - h1))) by
        filter_upwards [] with w
        rfl)
    simpa only [restartFourDeltaQuotientArithmetic,
      restartFourDeltaQuotientAlphaDeriv, Pi.div_apply,
      Pi.sub_apply, Pi.mul_apply, id_eq, one_mul, mul_one] using hquot'
  have heq :
      (fun w ↦ restartFourDeltaSyntheticArithmetic q h0 h1 w) =ᶠ[
        nhds z]
      (fun w ↦ restartFourDeltaQuotientArithmetic q h0 h1 w) := by
    filter_upwards [eventually_ne_nhds hz0, eventually_ne_nhds hz1]
      with w hw0 hw1
    simpa [h0, h1] using restartFourDeltaSynthetic_eq_quotientArithmetic hq
      (mul_ne_zero (sub_ne_zero.mpr hw0) (sub_ne_zero.mpr hw1))
  simpa [h0, h1] using (hs.congr_of_eventuallyEq heq.symm).unique hq'

private def restartFourPDiagonalKernelAlphaQuotientArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  let da := restartFourDeltaQuotientArithmetic q h0 h1 a
  let dda := restartFourDeltaQuotientAlphaDeriv q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let ddx := restartFourDeltaQuotientAlphaDeriv q h0 h1 x
  let pa := restartFourPArithmeticValue a
  let dpa := restartFourPArithmeticDeriv a
  let px := restartFourPArithmeticValue x
  let dpx := restartFourPArithmeticDeriv x
  let dux := restartFourReducedBaseAlphaDeriv da dda pa dpa dx px a x
  let ddux := restartFourReducedBaseZAlphaDerivArithmetic
    da dda pa dpa dx ddx px dpx a x
  dux * dpx - ddux * px

private def restartFourQDiagonalKernelAlphaQuotientArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  let da := restartFourDeltaQuotientArithmetic q h0 h1 a
  let dda := restartFourDeltaQuotientAlphaDeriv q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let ddx := restartFourDeltaQuotientAlphaDeriv q h0 h1 x
  let qa := restartFourQArithmeticValue q a
  let dqa := restartFourQArithmeticDeriv q a
  let qx := -restartFourC / restartFourPArithmeticValue x
  let dqx := restartFourQArithmeticDeriv q x
  let dux := restartFourReducedBaseAlphaDeriv da dda qa dqa dx qx a x
  let ddux := restartFourReducedBaseZAlphaDerivArithmetic
    da dda qa dqa dx ddx qx dqx a x
  dux * dqx - ddux * qx

private def restartFourPOffDiagonalKernelAlphaQuotientArithmetic
    (q a h0 h1 x z : ℝ) : ℝ :=
  let da := restartFourDeltaQuotientArithmetic q h0 h1 a
  let dda := restartFourDeltaQuotientAlphaDeriv q h0 h1 a
  let pa := restartFourPArithmeticValue a
  let dpa := restartFourPArithmeticDeriv a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let dz := restartFourDeltaPlusArithmetic h0 h1 z
  let px := restartFourPArithmeticValue x
  let pz := restartFourPArithmeticValue z
  let dbx := restartFourReducedBaseAlphaDeriv da dda pa dpa dx px a x
  let dbz := restartFourReducedBaseAlphaDeriv da dda pa dpa dz pz a z
  (dbz * px - dbx * pz) / (x - z)

private def restartFourQOffDiagonalKernelAlphaQuotientArithmetic
    (q a h0 h1 x z : ℝ) : ℝ :=
  let da := restartFourDeltaQuotientArithmetic q h0 h1 a
  let dda := restartFourDeltaQuotientAlphaDeriv q h0 h1 a
  let qa := restartFourQArithmeticValue q a
  let dqa := restartFourQArithmeticDeriv q a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let dz := restartFourDeltaPlusArithmetic h0 h1 z
  let qx := -restartFourC / restartFourPArithmeticValue x
  let qz := -restartFourC / restartFourPArithmeticValue z
  let dbx := restartFourReducedBaseAlphaDeriv da dda qa dqa dx qx a x
  let dbz := restartFourReducedBaseAlphaDeriv da dda qa dqa dz qz a z
  (dbz * qx - dbx * qz) / (x - z)

private def restartFourDeltaRatioAlphaQuotientArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  (restartFourDeltaPlusArithmetic h0 h1 x -
      restartFourDeltaQuotientArithmetic q h0 h1 a) / (x - a)

private def restartFourDeltaRatioAlphaDerivQuotientArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  let da := restartFourDeltaQuotientArithmetic q h0 h1 a
  let dda := restartFourDeltaQuotientAlphaDeriv q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  ((-dda) * (x - a) + (dx - da)) / (x - a) ^ 2

private def restartFourTangentRateDiagonalAlphaQuotientArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  restartFourTangentRateDiagonalAlphaScalarCellsArithmetic
    (restartFourPArithmeticValue x)
    (restartFourDeltaRatioAlphaQuotientArithmetic q a h0 h1 x)
    (restartFourDeltaRatioAlphaDerivQuotientArithmetic q a h0 h1 x)
    (restartFourDirectNormalPlusArithmetic q a x)
    (restartFourDirectNormalPlusAlphaDeriv q a x)
    (restartFourPDiagonalKernelAlphaQuotientArithmetic q a h0 h1 x)
    (restartFourQDiagonalKernelAlphaQuotientArithmetic q a h0 h1 x)

private def restartFourTangentRateOffDiagonalAlphaQuotientArithmetic
    (q a h0 h1 x y : ℝ) : ℝ :=
  restartFourTangentRateOffDiagonalAlphaScalarCellsArithmetic
    (restartFourPArithmeticValue x) (restartFourPArithmeticValue y)
    (restartFourDeltaRatioAlphaQuotientArithmetic q a h0 h1 y)
    (restartFourDeltaRatioAlphaDerivQuotientArithmetic q a h0 h1 y)
    (restartFourDirectNormalPlusArithmetic q a x)
    (restartFourDirectNormalPlusAlphaDeriv q a x)
    (restartFourPOffDiagonalKernelAlphaQuotientArithmetic q a h0 h1 x y)
    (restartFourQOffDiagonalKernelAlphaQuotientArithmetic q a h0 h1 x y)

private theorem restartFourTangentRateDiagonalAlphaQuotient_eq_synthetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourTangentRateDiagonalAlphaQuotientArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) =
      restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic q a
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q g))
        (restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic q a
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q g)) := by
  have hdena : (a - restartFourMinusRootBranch q 2) *
      (a - restartFourMinusRootBranch q 5) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr
    · have hh := restartFourCritical_removedZero_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
    · have hh := restartFourCritical_removedOne_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
  have hdenx : (restartFourExternalScalar q g -
        restartFourMinusRootBranch q 2) *
      (restartFourExternalScalar q g -
        restartFourMinusRootBranch q 5) ≠ 0 := by
    fin_cases g
    · have hx := restartFourCritical_externalZero_mem hq
      have hh0 := restartFourCritical_removedZero_mem hq
      have hh1 := restartFourCritical_removedOne_mem hq
      apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
        norm_num at hx hh0 hh1 ⊢ <;> linarith
    · have hx := restartFourCritical_externalOne_mem hq
      have hh0 := restartFourCritical_removedZero_mem hq
      have hh1 := restartFourCritical_removedOne_mem hq
      apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
        norm_num at hx hh0 hh1 ⊢ <;> linarith
  have hda := restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha
  have hdda := restartFourDeltaSyntheticZDeriv_eq_quotientAlphaDeriv hq hdena
  have hddx := restartFourDeltaSyntheticZDeriv_eq_quotientAlphaDeriv hq hdenx
  simp only [restartFourTangentRateDiagonalAlphaQuotientArithmetic,
    restartFourTangentRateDiagonalAlphaFromKernelCells_eq_scalarCells,
    restartFourPDiagonalKernelAlphaQuotientArithmetic,
    restartFourQDiagonalKernelAlphaQuotientArithmetic,
    restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic,
    restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic,
    restartFourDeltaRatioAlphaQuotientArithmetic,
    restartFourDeltaRatioAlphaDerivQuotientArithmetic,
    restartFourDeltaRatioSyntheticArithmetic,
    restartFourDeltaRatioSyntheticAlphaDerivArithmetic]
  rw [hda, hdda, hddx]
  congr 2
  ring

private theorem restartFourTangentRateOffDiagonalAlphaQuotient_eq_synthetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) {g h : Fin 2} (hgh : g ≠ h) :
    restartFourTangentRateOffDiagonalAlphaQuotientArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) =
      restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h)
        (restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic q a
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q g)
          (restartFourExternalScalar q h))
        (restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic q a
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q g)
          (restartFourExternalScalar q h)) := by
  have hdena : (a - restartFourMinusRootBranch q 2) *
      (a - restartFourMinusRootBranch q 5) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr
    · have hh := restartFourCritical_removedZero_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
    · have hh := restartFourCritical_removedOne_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
  have hda := restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha
  have hdda := restartFourDeltaSyntheticZDeriv_eq_quotientAlphaDeriv hq hdena
  simp only [restartFourTangentRateOffDiagonalAlphaQuotientArithmetic,
    restartFourTangentRateOffDiagonalAlphaFromKernelCells_eq_scalarCells,
    restartFourPOffDiagonalKernelAlphaQuotientArithmetic,
    restartFourQOffDiagonalKernelAlphaQuotientArithmetic,
    restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic,
    restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic,
    restartFourDeltaRatioAlphaQuotientArithmetic,
    restartFourDeltaRatioAlphaDerivQuotientArithmetic,
    restartFourDeltaRatioSyntheticArithmetic,
    restartFourDeltaRatioSyntheticAlphaDerivArithmetic]
  rw [hda, hdda]
  congr 2
  ring

private theorem restartFourTangentRateDiagonalAlphaScalarCellJet_realizesAt
    {px rq drq normal dnormal dkp dkq : RestartFourScalarJet}
    {PX RQ DRQ Normal DNormal DKP DKQ : ℝ → ℝ} {t : ℝ}
    (hpx : px.RealizesAt PX t) (hrq : rq.RealizesAt RQ t)
    (hdrq : drq.RealizesAt DRQ t) (hn : normal.RealizesAt Normal t)
    (hdn : dnormal.RealizesAt DNormal t) (hkp : dkp.RealizesAt DKP t)
    (hkq : dkq.RealizesAt DKQ t) :
    (restartFourTangentRateDiagonalAlphaScalarCellJet
      px rq drq normal dnormal dkp dkq).RealizesAt
      (fun s ↦ restartFourTangentRateDiagonalAlphaScalarCellsArithmetic
        (PX s) (RQ s) (DRQ s) (Normal s) (DNormal s) (DKP s) (DKQ s)) t := by
  apply ((realizesAt_const (-2 / restartFourC) t).mul
    ((((realizesAt_const (4 * restartFourC) t).mul hkp).add
      (((realizesAt_const (4 : ℝ) t).mul (hpx.mul hpx)).mul hkq)).sub
      ((hdn.mul hrq).add (hn.mul hdrq)))).congr_fun
  funext s
  simp only [restartFourTangentRateDiagonalAlphaScalarCellsArithmetic,
    pow_two, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]

private theorem restartFourTangentRateOffDiagonalAlphaScalarCellJet_realizesAt
    {px py rq drq normal dnormal dkp dkq : RestartFourScalarJet}
    {PX PY RQ DRQ Normal DNormal DKP DKQ : ℝ → ℝ} {t : ℝ}
    (hpx : px.RealizesAt PX t) (hpy : py.RealizesAt PY t)
    (hrq : rq.RealizesAt RQ t) (hdrq : drq.RealizesAt DRQ t)
    (hn : normal.RealizesAt Normal t) (hdn : dnormal.RealizesAt DNormal t)
    (hkp : dkp.RealizesAt DKP t) (hkq : dkq.RealizesAt DKQ t)
    (hpyne : py.value ≠ 0) :
    (restartFourTangentRateOffDiagonalAlphaScalarCellJet
      px py rq drq normal dnormal dkp dkq).RealizesAt
      (fun s ↦ restartFourTangentRateOffDiagonalAlphaScalarCellsArithmetic
        (PX s) (PY s) (RQ s) (DRQ s) (Normal s) (DNormal s)
        (DKP s) (DKQ s)) t := by
  have hquot := ((realizesAt_const restartFourC t).mul hkp).div hpy hpyne
  have hkernel := ((realizesAt_const (4 : ℝ) t).mul hpx).mul
    (hquot.add (hpy.mul hkq))
  apply ((realizesAt_const (-2 / restartFourC) t).mul
    (hkernel.sub ((hdn.mul hrq).add (hn.mul hdrq)))).congr_fun
  funext s
  simp only [restartFourTangentRateOffDiagonalAlphaScalarCellsArithmetic,
    Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]

private theorem restartFourPDiagonalKernelAlphaBranchJet_realizesAt_quotient
    {q a h0 h1 x : RestartFourScalarJet}
    {Q A H0 H1 X : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hh0 : h0.RealizesAt H0 t) (hh1 : h1.RealizesAt H1 t)
    (hx : x.RealizesAt X t)
    (hdena : (a.value - h0.value) * (a.value - h1.value) ≠ 0)
    (hdenx : (x.value - h0.value) * (x.value - h1.value) ≠ 0)
    (hpa : restartFourPArithmeticValue a.value ≠ 0)
    (hxa : x.value ≠ a.value) :
    (restartFourPDiagonalKernelAlphaBranchJet q a h0 h1 x).RealizesAt
      (fun s ↦ restartFourPDiagonalKernelAlphaQuotientArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X s)) t := by
  have hda := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 ha hdena
  have hdda := restartFourDeltaQuotientAlphaDerivJet_realizesAt
    hq hh0 hh1 ha hdena
  have hdx := restartFourDeltaPlusJet_realizesAt hh0 hh1 hx hdenx
  have hddx := restartFourDeltaQuotientAlphaDerivJet_realizesAt
    hq hh0 hh1 hx hdenx
  have hpaJet := restartFourPArithmeticJet_realizesAt ha
  have hdpa := restartFourPArithmeticDerivJet_realizesAt ha
  have hpx := restartFourPArithmeticJet_realizesAt hx
  have hdpx := restartFourPArithmeticDerivJet_realizesAt hx
  have hdux := restartFourReducedBaseAlphaDerivJet_realizesAt
    hda hdda hpaJet hdpa hdx hpx ha hx hpa hxa
  have hddux := restartFourReducedBaseZAlphaDerivCellJet_realizesAt
    hda hdda hpaJet hdpa hdx hddx hpx hdpx ha hx hpa hxa
  apply ((hdux.mul hdpx).sub (hddux.mul hpx)).congr_fun
  funext s
  rfl

private theorem restartFourQDiagonalKernelAlphaBranchJet_realizesAt_quotient
    {q a h0 h1 x : RestartFourScalarJet}
    {Q A H0 H1 X : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hh0 : h0.RealizesAt H0 t) (hh1 : h1.RealizesAt H1 t)
    (hx : x.RealizesAt X t)
    (hdena : (a.value - h0.value) * (a.value - h1.value) ≠ 0)
    (hdenx : (x.value - h0.value) * (x.value - h1.value) ≠ 0)
    (hqa : restartFourQArithmeticValue q.value a.value ≠ 0)
    (hpx : restartFourPArithmeticValue x.value ≠ 0)
    (hxa : x.value ≠ a.value) :
    (restartFourQDiagonalKernelAlphaBranchJet q a h0 h1 x).RealizesAt
      (fun s ↦ restartFourQDiagonalKernelAlphaQuotientArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X s)) t := by
  have hda := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 ha hdena
  have hdda := restartFourDeltaQuotientAlphaDerivJet_realizesAt
    hq hh0 hh1 ha hdena
  have hdx := restartFourDeltaPlusJet_realizesAt hh0 hh1 hx hdenx
  have hddx := restartFourDeltaQuotientAlphaDerivJet_realizesAt
    hq hh0 hh1 hx hdenx
  have hqaJet := restartFourQArithmeticJet_realizesAt hq ha
  have hdqa := restartFourQArithmeticDerivJet_realizesAt hq ha
  have hpxJet := restartFourPArithmeticJet_realizesAt hx
  have hqx := (realizesAt_const (-restartFourC) t).div hpxJet hpx
  have hdqx := restartFourQArithmeticDerivJet_realizesAt hq hx
  have hdux := restartFourReducedBaseAlphaDerivJet_realizesAt
    hda hdda hqaJet hdqa hdx hqx ha hx hqa hxa
  have hddux := restartFourReducedBaseZAlphaDerivCellJet_realizesAt
    hda hdda hqaJet hdqa hdx hddx hqx hdqx ha hx hqa hxa
  apply ((hdux.mul hdqx).sub (hddux.mul hqx)).congr_fun
  funext s
  simp only [restartFourQDiagonalKernelAlphaQuotientArithmetic,
    Pi.div_apply, Pi.mul_apply, Pi.sub_apply]

private theorem restartFourPOffDiagonalKernelAlphaBranchJet_realizesAt_quotient
    {q a h0 h1 x z : RestartFourScalarJet}
    {Q A H0 H1 X Z : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hh0 : h0.RealizesAt H0 t) (hh1 : h1.RealizesAt H1 t)
    (hx : x.RealizesAt X t) (hz : z.RealizesAt Z t)
    (hdena : (a.value - h0.value) * (a.value - h1.value) ≠ 0)
    (hdenx : (x.value - h0.value) * (x.value - h1.value) ≠ 0)
    (hdenz : (z.value - h0.value) * (z.value - h1.value) ≠ 0)
    (hpa : restartFourPArithmeticValue a.value ≠ 0)
    (hxa : x.value ≠ a.value) (hza : z.value ≠ a.value)
    (hxz : x.value ≠ z.value) :
    (restartFourPOffDiagonalKernelAlphaBranchJet q a h0 h1 x z).RealizesAt
      (fun s ↦ restartFourPOffDiagonalKernelAlphaQuotientArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X s) (Z s)) t := by
  have hda := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 ha hdena
  have hdda := restartFourDeltaQuotientAlphaDerivJet_realizesAt
    hq hh0 hh1 ha hdena
  have hdx := restartFourDeltaPlusJet_realizesAt hh0 hh1 hx hdenx
  have hdz := restartFourDeltaPlusJet_realizesAt hh0 hh1 hz hdenz
  have hpaJet := restartFourPArithmeticJet_realizesAt ha
  have hdpa := restartFourPArithmeticDerivJet_realizesAt ha
  have hpx := restartFourPArithmeticJet_realizesAt hx
  have hpz := restartFourPArithmeticJet_realizesAt hz
  have hdbx := restartFourReducedBaseAlphaDerivJet_realizesAt
    hda hdda hpaJet hdpa hdx hpx ha hx hpa hxa
  have hdbz := restartFourReducedBaseAlphaDerivJet_realizesAt
    hda hdda hpaJet hdpa hdz hpz ha hz hpa hza
  have hxz' : (sub x z).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hxz
  apply (((hdbz.mul hpx).sub (hdbx.mul hpz)).div
    (hx.sub hz) hxz').congr_fun
  funext s
  rfl

private theorem restartFourQOffDiagonalKernelAlphaBranchJet_realizesAt_quotient
    {q a h0 h1 x z : RestartFourScalarJet}
    {Q A H0 H1 X Z : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hh0 : h0.RealizesAt H0 t) (hh1 : h1.RealizesAt H1 t)
    (hx : x.RealizesAt X t) (hz : z.RealizesAt Z t)
    (hdena : (a.value - h0.value) * (a.value - h1.value) ≠ 0)
    (hdenx : (x.value - h0.value) * (x.value - h1.value) ≠ 0)
    (hdenz : (z.value - h0.value) * (z.value - h1.value) ≠ 0)
    (hqa : restartFourQArithmeticValue q.value a.value ≠ 0)
    (hpx : restartFourPArithmeticValue x.value ≠ 0)
    (hpz : restartFourPArithmeticValue z.value ≠ 0)
    (hxa : x.value ≠ a.value) (hza : z.value ≠ a.value)
    (hxz : x.value ≠ z.value) :
    (restartFourQOffDiagonalKernelAlphaBranchJet q a h0 h1 x z).RealizesAt
      (fun s ↦ restartFourQOffDiagonalKernelAlphaQuotientArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X s) (Z s)) t := by
  have hda := restartFourDeltaQuotientJet_realizesAt
    hq hh0 hh1 ha hdena
  have hdda := restartFourDeltaQuotientAlphaDerivJet_realizesAt
    hq hh0 hh1 ha hdena
  have hdx := restartFourDeltaPlusJet_realizesAt hh0 hh1 hx hdenx
  have hdz := restartFourDeltaPlusJet_realizesAt hh0 hh1 hz hdenz
  have hqaJet := restartFourQArithmeticJet_realizesAt hq ha
  have hdqa := restartFourQArithmeticDerivJet_realizesAt hq ha
  have hpxJet := restartFourPArithmeticJet_realizesAt hx
  have hpzJet := restartFourPArithmeticJet_realizesAt hz
  have hqx := (realizesAt_const (-restartFourC) t).div hpxJet hpx
  have hqz := (realizesAt_const (-restartFourC) t).div hpzJet hpz
  have hdbx := restartFourReducedBaseAlphaDerivJet_realizesAt
    hda hdda hqaJet hdqa hdx hqx ha hx hqa hxa
  have hdbz := restartFourReducedBaseAlphaDerivJet_realizesAt
    hda hdda hqaJet hdqa hdz hqz ha hz hqa hza
  have hxz' : (sub x z).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hxz
  apply (((hdbz.mul hqx).sub (hdbx.mul hqz)).div
    (hx.sub hz) hxz').congr_fun
  funext s
  simp only [restartFourQOffDiagonalKernelAlphaQuotientArithmetic,
    Pi.div_apply, Pi.mul_apply, Pi.sub_apply]

private theorem restartFourTangentRateDiagonalAlphaBranchCellJet_realizesAt_quotient
    {q a h0 h1 x : RestartFourScalarJet}
    {Q A H0 H1 X : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hh0 : h0.RealizesAt H0 t) (hh1 : h1.RealizesAt H1 t)
    (hx : x.RealizesAt X t)
    (hdena : (a.value - h0.value) * (a.value - h1.value) ≠ 0)
    (hdenx : (x.value - h0.value) * (x.value - h1.value) ≠ 0)
    (hpa : restartFourPArithmeticValue a.value ≠ 0)
    (hqa : restartFourQArithmeticValue q.value a.value ≠ 0)
    (hpx : restartFourPArithmeticValue x.value ≠ 0)
    (hxa : x.value ≠ a.value) :
    (restartFourTangentRateDiagonalAlphaBranchCellJet q a h0 h1 x
      (restartFourPDiagonalKernelAlphaBranchJet q a h0 h1 x)
      (restartFourQDiagonalKernelAlphaBranchJet q a h0 h1 x)).RealizesAt
      (fun s ↦ restartFourTangentRateDiagonalAlphaQuotientArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X s)) t := by
  have hpxJet := restartFourPArithmeticJet_realizesAt hx
  have hda := restartFourDeltaQuotientJet_realizesAt hq hh0 hh1 ha hdena
  have hdda := restartFourDeltaQuotientAlphaDerivJet_realizesAt
    hq hh0 hh1 ha hdena
  have hdx := restartFourDeltaPlusJet_realizesAt hh0 hh1 hx hdenx
  have hxa' : (sub x a).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hxa
  have hrq := (hdx.sub hda).div (hx.sub ha) hxa'
  have hxaSq := (hx.sub ha).mul (hx.sub ha)
  have hxaSq' : (mul (sub x a) (sub x a)).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul] using mul_ne_zero hxa' hxa'
  have hdrq := (((hdda.neg.mul (hx.sub ha)).add (hdx.sub hda)).div
    hxaSq hxaSq')
  have hn := restartFourDirectNormalPlusJet_realizesAt hq ha hx hpa hqa hxa
  have hdn := restartFourDirectNormalPlusAlphaDerivJet_realizesAt
    hq ha hx hpa hqa hxa
  have hkp := restartFourPDiagonalKernelAlphaBranchJet_realizesAt_quotient
    hq ha hh0 hh1 hx hdena hdenx hpa hxa
  have hkq := restartFourQDiagonalKernelAlphaBranchJet_realizesAt_quotient
    hq ha hh0 hh1 hx hdena hdenx hqa hpx hxa
  have hs := restartFourTangentRateDiagonalAlphaScalarCellJet_realizesAt
    hpxJet hrq hdrq hn hdn hkp hkq
  simpa only [restartFourTangentRateDiagonalAlphaBranchCellJet,
    restartFourDeltaRatioAlphaBranchJet,
    restartFourDeltaRatioAlphaDerivBranchJet,
    restartFourTangentRateDiagonalAlphaQuotientArithmetic,
    restartFourDeltaRatioAlphaQuotientArithmetic,
    restartFourDeltaRatioAlphaDerivQuotientArithmetic, pow_two,
    Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    Pi.neg_apply] using hs

private theorem restartFourTangentRateOffDiagonalAlphaBranchCellJet_realizesAt_quotient
    {q a h0 h1 x y : RestartFourScalarJet}
    {Q A H0 H1 X Y : ℝ → ℝ} {t : ℝ}
    (hq : q.RealizesAt Q t) (ha : a.RealizesAt A t)
    (hh0 : h0.RealizesAt H0 t) (hh1 : h1.RealizesAt H1 t)
    (hx : x.RealizesAt X t) (hy : y.RealizesAt Y t)
    (hdena : (a.value - h0.value) * (a.value - h1.value) ≠ 0)
    (hdenx : (x.value - h0.value) * (x.value - h1.value) ≠ 0)
    (hdeny : (y.value - h0.value) * (y.value - h1.value) ≠ 0)
    (hpa : restartFourPArithmeticValue a.value ≠ 0)
    (hqa : restartFourQArithmeticValue q.value a.value ≠ 0)
    (hpx : restartFourPArithmeticValue x.value ≠ 0)
    (hpy : restartFourPArithmeticValue y.value ≠ 0)
    (hxa : x.value ≠ a.value) (hya : y.value ≠ a.value)
    (hxy : x.value ≠ y.value) :
    (restartFourTangentRateOffDiagonalAlphaBranchCellJet q a h0 h1 x y
      (restartFourPOffDiagonalKernelAlphaBranchJet q a h0 h1 x y)
      (restartFourQOffDiagonalKernelAlphaBranchJet q a h0 h1 x y)).RealizesAt
      (fun s ↦ restartFourTangentRateOffDiagonalAlphaQuotientArithmetic
        (Q s) (A s) (H0 s) (H1 s) (X s) (Y s)) t := by
  have hpxJet := restartFourPArithmeticJet_realizesAt hx
  have hpyJet := restartFourPArithmeticJet_realizesAt hy
  have hda := restartFourDeltaQuotientJet_realizesAt hq hh0 hh1 ha hdena
  have hdda := restartFourDeltaQuotientAlphaDerivJet_realizesAt
    hq hh0 hh1 ha hdena
  have hdy := restartFourDeltaPlusJet_realizesAt hh0 hh1 hy hdeny
  have hya' : (sub y a).value ≠ 0 := by
    simpa only [RestartFourScalarJet.sub] using sub_ne_zero.mpr hya
  have hrq := (hdy.sub hda).div (hy.sub ha) hya'
  have hyaSq := (hy.sub ha).mul (hy.sub ha)
  have hyaSq' : (mul (sub y a) (sub y a)).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul] using mul_ne_zero hya' hya'
  have hdrq := (((hdda.neg.mul (hy.sub ha)).add (hdy.sub hda)).div
    hyaSq hyaSq')
  have hn := restartFourDirectNormalPlusJet_realizesAt hq ha hx hpa hqa hxa
  have hdn := restartFourDirectNormalPlusAlphaDerivJet_realizesAt
    hq ha hx hpa hqa hxa
  have hkp := restartFourPOffDiagonalKernelAlphaBranchJet_realizesAt_quotient
    hq ha hh0 hh1 hx hy hdena hdenx hdeny hpa hxa hya hxy
  have hkq := restartFourQOffDiagonalKernelAlphaBranchJet_realizesAt_quotient
    hq ha hh0 hh1 hx hy hdena hdenx hdeny hqa hpx hpy hxa hya hxy
  have hs := restartFourTangentRateOffDiagonalAlphaScalarCellJet_realizesAt
    hpxJet hpyJet hrq hdrq hn hdn hkp hkq hpy
  simpa only [restartFourTangentRateOffDiagonalAlphaBranchCellJet,
    restartFourDeltaRatioAlphaBranchJet,
    restartFourDeltaRatioAlphaDerivBranchJet,
    restartFourTangentRateOffDiagonalAlphaQuotientArithmetic,
    restartFourDeltaRatioAlphaQuotientArithmetic,
    restartFourDeltaRatioAlphaDerivQuotientArithmetic, pow_two,
    Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    Pi.neg_apply] using hs

private lemma restartFourScalarJet_sub_swap
    (u v : RestartFourScalarJet) :
    sub u v = neg (sub v u) := by
  cases u with
  | mk uv us =>
    cases v with
    | mk vv vs =>
      simp [RestartFourScalarJet.sub, RestartFourScalarJet.neg] <;> ring

private lemma restartFourScalarJet_div_neg_neg
    (u v : RestartFourScalarJet) :
    div (neg u) (neg v) = div u v := by
  cases u with
  | mk uv us =>
    cases v with
    | mk vv vs =>
      simp [RestartFourScalarJet.div, RestartFourScalarJet.neg] <;> ring

private lemma restartFourScalarJet_div_sub_swap
    (u v x z : RestartFourScalarJet) :
    div (sub u v) (sub x z) = div (sub v u) (sub z x) := by
  rw [restartFourScalarJet_sub_swap v u,
    restartFourScalarJet_sub_swap z x,
    restartFourScalarJet_div_neg_neg]

private theorem restartFourPOffDiagonalKernelAlphaBranchJet_swap
    (q a h0 h1 x z : RestartFourScalarJet) :
    restartFourPOffDiagonalKernelAlphaBranchJet q a h0 h1 x z =
      restartFourPOffDiagonalKernelAlphaBranchJet q a h0 h1 z x := by
  simp only [restartFourPOffDiagonalKernelAlphaBranchJet,
    restartFourPOffDiagonalKernelAlphaCellJet]
  apply restartFourScalarJet_div_sub_swap

private theorem restartFourQOffDiagonalKernelAlphaBranchJet_swap
    (q a h0 h1 x z : RestartFourScalarJet) :
    restartFourQOffDiagonalKernelAlphaBranchJet q a h0 h1 x z =
      restartFourQOffDiagonalKernelAlphaBranchJet q a h0 h1 z x := by
  simp only [restartFourQOffDiagonalKernelAlphaBranchJet,
    restartFourQOffDiagonalKernelAlphaCellJet]
  apply restartFourScalarJet_div_sub_swap

private def restartFourCriticalTangentAlphaDiagonalCellJet
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) (g : Fin 2) :
    RestartFourScalarJet :=
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x := restartFourExternalScalar q g
  let jq : RestartFourScalarJet := ⟨q, 1⟩
  let ja : RestartFourScalarJet :=
    ⟨a, deriv (restartFourCriticalAlpha hb) q⟩
  let jh0 : RestartFourScalarJet :=
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
  let jh1 : RestartFourScalarJet :=
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
  let jx : RestartFourScalarJet :=
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩
  restartFourTangentRateDiagonalAlphaBranchCellJet jq ja jh0 jh1 jx
    (restartFourPDiagonalKernelAlphaBranchJet jq ja jh0 jh1 jx)
    (restartFourQDiagonalKernelAlphaBranchJet jq ja jh0 jh1 jx)

private def restartFourCriticalTangentAlphaOffDiagonalCellJet
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) (h g : Fin 2) :
    RestartFourScalarJet :=
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x := restartFourExternalScalar q g
  let y := restartFourExternalScalar q h
  let jq : RestartFourScalarJet := ⟨q, 1⟩
  let ja : RestartFourScalarJet :=
    ⟨a, deriv (restartFourCriticalAlpha hb) q⟩
  let jh0 : RestartFourScalarJet :=
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
  let jh1 : RestartFourScalarJet :=
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
  let jx : RestartFourScalarJet :=
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩
  let jy : RestartFourScalarJet :=
    ⟨y, restartFourPlusRootQDerivArithmetic y⟩
  restartFourTangentRateOffDiagonalAlphaBranchCellJet jq ja jh0 jh1 jx jy
    (restartFourPOffDiagonalKernelAlphaBranchJet jq ja jh0 jh1 jx jy)
    (restartFourQOffDiagonalKernelAlphaBranchJet jq ja jh0 jh1 jx jy)

private lemma restartFourCritical_alpha_removed_den_ne
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    (restartFourCriticalAlpha hb q - restartFourMinusRootBranch q 2) *
      (restartFourCriticalAlpha hb q - restartFourMinusRootBranch q 5) ≠ 0 := by
  have ha := (restartFourCriticalAlpha_spec hb hq).1
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
    norm_num [restartFourAlphaInterval] at ha hh0 hh1 ⊢ <;> linarith

private lemma restartFourCritical_external_removed_den_ne
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    (restartFourExternalScalar q g - restartFourMinusRootBranch q 2) *
      (restartFourExternalScalar q g - restartFourMinusRootBranch q 5) ≠ 0 := by
  fin_cases g
  · have hx := restartFourCritical_externalZero_mem hq
    have hh0 := restartFourCritical_removedZero_mem hq
    have hh1 := restartFourCritical_removedOne_mem hq
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num at hx hh0 hh1 ⊢ <;> linarith
  · have hx := restartFourCritical_externalOne_mem hq
    have hh0 := restartFourCritical_removedZero_mem hq
    have hh1 := restartFourCritical_removedOne_mem hq
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num at hx hh0 hh1 ⊢ <;> linarith

private theorem restartFourCriticalTangentAlphaDiagonalCellJet_realizesAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    (restartFourCriticalTangentAlphaDiagonalCellJet hb q g).RealizesAt
      (fun t ↦ restartFourTangentRateDiagonalAlphaQuotientArithmetic t
        (restartFourCriticalAlpha hb t)
        (restartFourMinusRootBranch t 2)
        (restartFourMinusRootBranch t 5)
        (restartFourExternalScalar t g)) q := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x := restartFourExternalScalar q g
  let jq : RestartFourScalarJet := ⟨q, 1⟩
  let ja : RestartFourScalarJet :=
    ⟨a, deriv (restartFourCriticalAlpha hb) q⟩
  let jh0 : RestartFourScalarJet :=
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
  let jh1 : RestartFourScalarJet :=
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
  let jx : RestartFourScalarJet :=
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩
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
  have hjx : jx.RealizesAt (fun t ↦ restartFourExternalScalar t g) q := by
    simpa [jx, x, restartFourExternalScalar] using
      realizesAt_mk (restartFourPlusRootBranch_hasDerivAt hq
        (restartFourExternalIndex g))
  have haClosed : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have hdena : (a - h0) * (a - h1) ≠ 0 := by
    simpa [a, h0, h1] using restartFourCritical_alpha_removed_den_ne hb hq
  have hdenx : (x - h0) * (x - h1) ≠ 0 := by
    simpa [x, h0, h1] using restartFourCritical_external_removed_den_ne hq g
  have hpa := restartFourPArithmetic_alpha_ne_zero haClosed
  have hqa := restartFourQArithmetic_alpha_ne_zero hq haClosed
  have hpx := restartFourPArithmetic_external_ne_zero hq g
  have hxa : x ≠ a := by
    simpa [x, a] using restartFourExternalScalar_ne_alpha hq haClosed g
  simpa [restartFourCriticalTangentAlphaDiagonalCellJet,
    jq, ja, jh0, jh1, jx, a, h0, h1, x, id] using
    restartFourTangentRateDiagonalAlphaBranchCellJet_realizesAt_quotient
      hjq hja hjh0 hjh1 hjx hdena hdenx hpa hqa hpx hxa

private theorem restartFourCriticalTangentAlphaOffDiagonalCellJet_realizesAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) {h g : Fin 2}
    (hgh : g ≠ h) :
    (restartFourCriticalTangentAlphaOffDiagonalCellJet hb q h g).RealizesAt
      (fun t ↦ restartFourTangentRateOffDiagonalAlphaQuotientArithmetic t
        (restartFourCriticalAlpha hb t)
        (restartFourMinusRootBranch t 2)
        (restartFourMinusRootBranch t 5)
        (restartFourExternalScalar t g)
        (restartFourExternalScalar t h)) q := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x := restartFourExternalScalar q g
  let y := restartFourExternalScalar q h
  let jq : RestartFourScalarJet := ⟨q, 1⟩
  let ja : RestartFourScalarJet :=
    ⟨a, deriv (restartFourCriticalAlpha hb) q⟩
  let jh0 : RestartFourScalarJet :=
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
  let jh1 : RestartFourScalarJet :=
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
  let jx : RestartFourScalarJet :=
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩
  let jy : RestartFourScalarJet :=
    ⟨y, restartFourPlusRootQDerivArithmetic y⟩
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
  have hjx : jx.RealizesAt (fun t ↦ restartFourExternalScalar t g) q := by
    simpa [jx, x, restartFourExternalScalar] using
      realizesAt_mk (restartFourPlusRootBranch_hasDerivAt hq
        (restartFourExternalIndex g))
  have hjy : jy.RealizesAt (fun t ↦ restartFourExternalScalar t h) q := by
    simpa [jy, y, restartFourExternalScalar] using
      realizesAt_mk (restartFourPlusRootBranch_hasDerivAt hq
        (restartFourExternalIndex h))
  have haClosed : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have hdena : (a - h0) * (a - h1) ≠ 0 := by
    simpa [a, h0, h1] using restartFourCritical_alpha_removed_den_ne hb hq
  have hdenx : (x - h0) * (x - h1) ≠ 0 := by
    simpa [x, h0, h1] using restartFourCritical_external_removed_den_ne hq g
  have hdeny : (y - h0) * (y - h1) ≠ 0 := by
    simpa [y, h0, h1] using restartFourCritical_external_removed_den_ne hq h
  have hpa := restartFourPArithmetic_alpha_ne_zero haClosed
  have hqa := restartFourQArithmetic_alpha_ne_zero hq haClosed
  have hpx := restartFourPArithmetic_external_ne_zero hq g
  have hpy := restartFourPArithmetic_external_ne_zero hq h
  have hxa : x ≠ a := by
    simpa [x, a] using restartFourExternalScalar_ne_alpha hq haClosed g
  have hya : y ≠ a := by
    simpa [y, a] using restartFourExternalScalar_ne_alpha hq haClosed h
  have hxy : x ≠ y := by
    simpa [x, y] using restartFourExternalScalar_ne_of_ne hq hgh
  simpa [restartFourCriticalTangentAlphaOffDiagonalCellJet,
    jq, ja, jh0, jh1, jx, jy, a, h0, h1, x, y, id] using
    restartFourTangentRateOffDiagonalAlphaBranchCellJet_realizesAt_quotient
      hjq hja hjh0 hjh1 hjx hjy hdena hdenx hdeny
      hpa hqa hpx hpy hxa hya hxy

private theorem restartFourCriticalTangentAlphaDiagonalCellJet_slope_eq
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    (restartFourCriticalTangentAlphaDiagonalCellJet hb q g).slope =
      restartFourTangentRateAlphaCriticalBranchDerivArithmetic hb q g g := by
  have hquot := restartFourCriticalTangentAlphaDiagonalCellJet_realizesAt
    hb hq g
  have hdirect : HasDerivWithinAt
      (fun t ↦ restartFourTangentRatePlusAlphaDerivArithmetic t
        (restartFourCriticalAlpha hb t)
        (restartFourMinusRootBranch t 2)
        (restartFourMinusRootBranch t 5)
        (restartFourExternalScalar t g)
        (restartFourExternalScalar t g)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch t 2)
          (restartFourMinusRootBranch t 5)
          (restartFourExternalScalar t g)))
      (restartFourCriticalTangentAlphaDiagonalCellJet hb q g).slope
      restartFourQInterval q := by
    refine hquot.1.hasDerivWithinAt.congr_of_mem ?_ hq
    intro t ht
    exact (restartFourTangentRatePlusAlphaDeriv_eq_diagonalKernelCells ht
      (restartFourCriticalAlpha_mem_interior hb ht) g).trans
        (restartFourTangentRateDiagonalAlphaQuotient_eq_synthetic ht
          (restartFourCriticalAlpha_spec hb ht).1 g).symm
  have hactual :=
    (restartFourTangentRatePlusAlphaCriticalBranch_hasDerivAt hb hq g g)
      |>.hasDerivWithinAt (s := restartFourQInterval)
  have hu := restartFourQInterval_uniqueDiffOn q hq
  exact (hdirect.derivWithin hu).symm.trans (hactual.derivWithin hu)

private theorem restartFourCriticalTangentAlphaOffDiagonalCellJet_slope_eq
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) {h g : Fin 2}
    (hgh : g ≠ h) :
    (restartFourCriticalTangentAlphaOffDiagonalCellJet hb q h g).slope =
      restartFourTangentRateAlphaCriticalBranchDerivArithmetic hb q h g := by
  have hquot := restartFourCriticalTangentAlphaOffDiagonalCellJet_realizesAt
    hb hq hgh
  have hdirect : HasDerivWithinAt
      (fun t ↦ restartFourTangentRatePlusAlphaDerivArithmetic t
        (restartFourCriticalAlpha hb t)
        (restartFourMinusRootBranch t 2)
        (restartFourMinusRootBranch t 5)
        (restartFourExternalScalar t g)
        (restartFourExternalScalar t h)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch t 2)
          (restartFourMinusRootBranch t 5)
          (restartFourExternalScalar t h)))
      (restartFourCriticalTangentAlphaOffDiagonalCellJet hb q h g).slope
      restartFourQInterval q := by
    refine hquot.1.hasDerivWithinAt.congr_of_mem ?_ hq
    intro t ht
    exact (restartFourTangentRatePlusAlphaDeriv_eq_offDiagonalKernelCells ht
      (restartFourCriticalAlpha_mem_interior hb ht) hgh).trans
        (restartFourTangentRateOffDiagonalAlphaQuotient_eq_synthetic ht
          (restartFourCriticalAlpha_spec hb ht).1 hgh).symm
  have hactual :=
    (restartFourTangentRatePlusAlphaCriticalBranch_hasDerivAt hb hq h g)
      |>.hasDerivWithinAt (s := restartFourQInterval)
  have hu := restartFourQInterval_uniqueDiffOn q hq
  exact (hdirect.derivWithin hu).symm.trans (hactual.derivWithin hu)

private theorem restartFourPDiagonalKernelAlphaQuotient_eq_synthetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourPDiagonalKernelAlphaQuotientArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) =
      restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) := by
  have hdena : (a - restartFourMinusRootBranch q 2) *
      (a - restartFourMinusRootBranch q 5) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr
    · have hh := restartFourCritical_removedZero_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
    · have hh := restartFourCritical_removedOne_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
  have hdenx := restartFourCritical_external_removed_den_ne hq g
  have hda := restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha
  have hdda := restartFourDeltaSyntheticZDeriv_eq_quotientAlphaDeriv hq hdena
  have hddx := restartFourDeltaSyntheticZDeriv_eq_quotientAlphaDeriv hq hdenx
  simp only [restartFourPDiagonalKernelAlphaQuotientArithmetic,
    restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic]
  rw [hda, hdda, hddx]

private theorem restartFourQDiagonalKernelAlphaQuotient_eq_synthetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourQDiagonalKernelAlphaQuotientArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) =
      restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) := by
  have hdena : (a - restartFourMinusRootBranch q 2) *
      (a - restartFourMinusRootBranch q 5) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr
    · have hh := restartFourCritical_removedZero_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
    · have hh := restartFourCritical_removedOne_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
  have hdenx := restartFourCritical_external_removed_den_ne hq g
  have hda := restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha
  have hdda := restartFourDeltaSyntheticZDeriv_eq_quotientAlphaDeriv hq hdena
  have hddx := restartFourDeltaSyntheticZDeriv_eq_quotientAlphaDeriv hq hdenx
  simp only [restartFourQDiagonalKernelAlphaQuotientArithmetic,
    restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic]
  rw [hda, hdda, hddx]

private theorem restartFourPOffDiagonalKernelAlphaQuotient_eq_synthetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g h : Fin 2) :
    restartFourPOffDiagonalKernelAlphaQuotientArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) =
      restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) := by
  have hdena : (a - restartFourMinusRootBranch q 2) *
      (a - restartFourMinusRootBranch q 5) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr
    · have hh := restartFourCritical_removedZero_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
    · have hh := restartFourCritical_removedOne_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
  have hda := restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha
  have hdda := restartFourDeltaSyntheticZDeriv_eq_quotientAlphaDeriv hq hdena
  simp only [restartFourPOffDiagonalKernelAlphaQuotientArithmetic,
    restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic]
  rw [hda, hdda]

private theorem restartFourQOffDiagonalKernelAlphaQuotient_eq_synthetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g h : Fin 2) :
    restartFourQOffDiagonalKernelAlphaQuotientArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) =
      restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) := by
  have hdena : (a - restartFourMinusRootBranch q 2) *
      (a - restartFourMinusRootBranch q 5) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr
    · have hh := restartFourCritical_removedZero_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
    · have hh := restartFourCritical_removedOne_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
  have hda := restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha
  have hdda := restartFourDeltaSyntheticZDeriv_eq_quotientAlphaDeriv hq hdena
  simp only [restartFourQOffDiagonalKernelAlphaQuotientArithmetic,
    restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic]
  rw [hda, hdda]

private theorem restartFourPDiagonalKernelAlphaBranchJet_value_eq_quotient
    (q a h0 h1 x : RestartFourScalarJet) :
    (restartFourPDiagonalKernelAlphaBranchJet q a h0 h1 x).value =
      restartFourPDiagonalKernelAlphaQuotientArithmetic
        q.value a.value h0.value h1.value x.value := by
  simp only [restartFourPDiagonalKernelAlphaBranchJet,
    restartFourPDiagonalKernelAlphaCellJet,
    restartFourPDiagonalKernelAlphaQuotientArithmetic,
    restartFourReducedBaseZAlphaDerivCellJet_value,
    restartFourReducedBaseAlphaDerivJet_value,
    restartFourDeltaQuotientAlphaDerivJet_value,
    restartFourDeltaQuotientJet_value, restartFourDeltaPlusJet_value,
    restartFourPArithmeticJet_value, restartFourPArithmeticDerivJet_value,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul]

private theorem restartFourQDiagonalKernelAlphaBranchJet_value_eq_quotient
    (q a h0 h1 x : RestartFourScalarJet) :
    (restartFourQDiagonalKernelAlphaBranchJet q a h0 h1 x).value =
      restartFourQDiagonalKernelAlphaQuotientArithmetic
        q.value a.value h0.value h1.value x.value := by
  simp only [restartFourQDiagonalKernelAlphaBranchJet,
    restartFourQDiagonalKernelAlphaCellJet,
    restartFourQDiagonalKernelAlphaQuotientArithmetic,
    restartFourReducedBaseZAlphaDerivCellJet_value,
    restartFourReducedBaseAlphaDerivJet_value,
    restartFourDeltaQuotientAlphaDerivJet_value,
    restartFourDeltaQuotientJet_value, restartFourDeltaPlusJet_value,
    restartFourPArithmeticJet_value, restartFourQArithmeticJet_value,
    restartFourQArithmeticDerivJet_value,
    RestartFourScalarJet.const, RestartFourScalarJet.div,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul]

private theorem restartFourPOffDiagonalKernelAlphaBranchJet_value_eq_quotient
    (q a h0 h1 x z : RestartFourScalarJet) :
    (restartFourPOffDiagonalKernelAlphaBranchJet q a h0 h1 x z).value =
      restartFourPOffDiagonalKernelAlphaQuotientArithmetic
        q.value a.value h0.value h1.value x.value z.value := by
  simp only [restartFourPOffDiagonalKernelAlphaBranchJet,
    restartFourPOffDiagonalKernelAlphaCellJet,
    restartFourPOffDiagonalKernelAlphaQuotientArithmetic,
    restartFourReducedBaseAlphaDerivJet_value,
    restartFourDeltaQuotientAlphaDerivJet_value,
    restartFourDeltaQuotientJet_value, restartFourDeltaPlusJet_value,
    restartFourPArithmeticJet_value, restartFourPArithmeticDerivJet_value,
    RestartFourScalarJet.div, RestartFourScalarJet.sub,
    RestartFourScalarJet.mul]

private theorem restartFourQOffDiagonalKernelAlphaBranchJet_value_eq_quotient
    (q a h0 h1 x z : RestartFourScalarJet) :
    (restartFourQOffDiagonalKernelAlphaBranchJet q a h0 h1 x z).value =
      restartFourQOffDiagonalKernelAlphaQuotientArithmetic
        q.value a.value h0.value h1.value x.value z.value := by
  simp only [restartFourQOffDiagonalKernelAlphaBranchJet,
    restartFourQOffDiagonalKernelAlphaCellJet,
    restartFourQOffDiagonalKernelAlphaQuotientArithmetic,
    restartFourReducedBaseAlphaDerivJet_value,
    restartFourDeltaQuotientAlphaDerivJet_value,
    restartFourDeltaQuotientJet_value, restartFourDeltaPlusJet_value,
    restartFourPArithmeticJet_value, restartFourQArithmeticJet_value,
    restartFourQArithmeticDerivJet_value,
    RestartFourScalarJet.const, RestartFourScalarJet.div,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul]

private theorem restartFourDeltaRatioAlphaBranchJet_value_eq_synthetic
    {q a alphaSlope : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    (restartFourDeltaRatioAlphaBranchJet
      ⟨q, 1⟩ ⟨a, alphaSlope⟩
      ⟨restartFourMinusRootBranch q 2,
        restartFourMinusRootQDerivArithmetic
          (restartFourMinusRootBranch q 2)⟩
      ⟨restartFourMinusRootBranch q 5,
        restartFourMinusRootQDerivArithmetic
          (restartFourMinusRootBranch q 5)⟩
      ⟨restartFourExternalScalar q g,
        restartFourPlusRootQDerivArithmetic
          (restartFourExternalScalar q g)⟩).value =
      restartFourDeltaRatioSyntheticArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) := by
  have hda := restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha
  simp only [restartFourDeltaRatioAlphaBranchJet,
    restartFourDeltaRatioSyntheticArithmetic,
    restartFourDeltaQuotientJet_value, restartFourDeltaPlusJet_value,
    RestartFourScalarJet.div, RestartFourScalarJet.sub]
  rw [hda]

private theorem restartFourDeltaRatioAlphaDerivBranchJet_value_eq_synthetic
    {q a alphaSlope : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    (restartFourDeltaRatioAlphaDerivBranchJet
      ⟨q, 1⟩ ⟨a, alphaSlope⟩
      ⟨restartFourMinusRootBranch q 2,
        restartFourMinusRootQDerivArithmetic
          (restartFourMinusRootBranch q 2)⟩
      ⟨restartFourMinusRootBranch q 5,
        restartFourMinusRootQDerivArithmetic
          (restartFourMinusRootBranch q 5)⟩
      ⟨restartFourExternalScalar q g,
        restartFourPlusRootQDerivArithmetic
          (restartFourExternalScalar q g)⟩).value =
      restartFourDeltaRatioSyntheticAlphaDerivArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) := by
  have hdena : (a - restartFourMinusRootBranch q 2) *
      (a - restartFourMinusRootBranch q 5) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr
    · have hh := restartFourCritical_removedZero_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
    · have hh := restartFourCritical_removedOne_mem hq
      norm_num [restartFourAlphaInterval] at ha hh ⊢
      linarith
  have hda := restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha
  have hdda := restartFourDeltaSyntheticZDeriv_eq_quotientAlphaDeriv hq hdena
  simp only [restartFourDeltaRatioAlphaDerivBranchJet,
    restartFourDeltaRatioSyntheticAlphaDerivArithmetic,
    restartFourDeltaQuotientAlphaDerivJet_value,
    restartFourDeltaQuotientJet_value, restartFourDeltaPlusJet_value,
    RestartFourScalarJet.neg, RestartFourScalarJet.add,
    RestartFourScalarJet.div, RestartFourScalarJet.sub,
    RestartFourScalarJet.mul, pow_two]
  rw [hda, hdda]
  ring

theorem restartFourCriticalSpectralTangentAlphaSlopeBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    let c := restartFourCriticalSpectralCellJets hb q
    c.ta00.slope ∈ Icc (38430 : ℝ) (38640 : ℝ) ∧
    c.ta01.slope ∈ Icc (18.88 : ℝ) (18.95 : ℝ) ∧
    c.ta10.slope ∈ Icc (-219180 : ℝ) (-218970 : ℝ) ∧
    c.ta11.slope ∈ Icc (4.27 : ℝ) (4.35 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  let x1 := restartFourExternalScalar q 1
  let alphaSlope := deriv (restartFourCriticalAlpha hb) q
  let jq : RestartFourScalarJet := ⟨q, 1⟩
  let ja : RestartFourScalarJet := ⟨a, alphaSlope⟩
  let jh0 : RestartFourScalarJet :=
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
  let jh1 : RestartFourScalarJet :=
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
  let jx0 : RestartFourScalarJet :=
    ⟨x0, restartFourPlusRootQDerivArithmetic x0⟩
  let jx1 : RestartFourScalarJet :=
    ⟨x1, restartFourPlusRootQDerivArithmetic x1⟩
  let jp0 := restartFourPArithmeticJet jx0
  let jp1 := restartFourPArithmeticJet jx1
  let jr0 := restartFourDeltaRatioAlphaBranchJet jq ja jh0 jh1 jx0
  let jr1 := restartFourDeltaRatioAlphaBranchJet jq ja jh0 jh1 jx1
  let jdr0 := restartFourDeltaRatioAlphaDerivBranchJet jq ja jh0 jh1 jx0
  let jdr1 := restartFourDeltaRatioAlphaDerivBranchJet jq ja jh0 jh1 jx1
  let jn0 := restartFourDirectNormalPlusJet jq ja jx0
  let jn1 := restartFourDirectNormalPlusJet jq ja jx1
  let jdn0 := restartFourDirectNormalPlusAlphaDerivJet jq ja jx0
  let jdn1 := restartFourDirectNormalPlusAlphaDerivJet jq ja jx1
  let jkp0 := restartFourPDiagonalKernelAlphaBranchJet jq ja jh0 jh1 jx0
  let jkq0 := restartFourQDiagonalKernelAlphaBranchJet jq ja jh0 jh1 jx0
  let jkp1 := restartFourPDiagonalKernelAlphaBranchJet jq ja jh0 jh1 jx1
  let jkq1 := restartFourQDiagonalKernelAlphaBranchJet jq ja jh0 jh1 jx1
  let jkp01 := restartFourPOffDiagonalKernelAlphaBranchJet
    jq ja jh0 jh1 jx0 jx1
  let jkq01 := restartFourQOffDiagonalKernelAlphaBranchJet
    jq ja jh0 jh1 jx0 jx1
  let jkp10 := restartFourPOffDiagonalKernelAlphaBranchJet
    jq ja jh0 jh1 jx1 jx0
  let jkq10 := restartFourQOffDiagonalKernelAlphaBranchJet
    jq ja jh0 jh1 jx1 jx0
  have hq' : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha := restartFourCriticalAlpha_mem_transported hb hq
  have haClosed : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have hs := restartFourCriticalAlpha_deriv_tightBounds hb hq
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx0 := restartFourCritical_externalZero_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hprimitive := restartFourCriticalSpectralPrimitiveSlopeBounds hb hq

  have hp0v : jp0.value ∈ Icc (-51.139708 : ℝ) (-51.139707 : ℝ) := by
    simpa [jp0, jx0] using
      restartFourCriticalAlphaTightRatePValue0_raw x0 hx0
  have hp0s : jp0.slope ∈ Icc (0.0210737 : ℝ) (0.0210739 : ℝ) := by
    simpa [jp0, jx0, restartFourPValueAlphaBranchSlopeArithmetic] using
      restartFourPValueAlphaBranchSlope0_raw x0 hx0
  have hp1v : jp1.value ∈ Icc (0.0052992849 : ℝ) (0.0052992850 : ℝ) := by
    simpa [jp1, jx1] using
      restartFourCriticalAlphaTightRatePValue1_raw x1 hx1
  have hp1s : jp1.slope ∈ Icc (0.0013101 : ℝ) (0.0013104 : ℝ) := by
    simpa [jp1, jx1, restartFourPValueAlphaBranchSlopeArithmetic] using
      restartFourPValueAlphaBranchSlope1_raw x1 hx1

  have hr0v : jr0.value ∈ Icc (-7.352885 : ℝ) (-7.352883 : ℝ) := by
    rw [show jr0.value = restartFourDeltaRatioSyntheticArithmetic
        q a h0 h1 x0 by
      simpa [jr0, jq, ja, jh0, jh1, jx0, a, h0, h1, x0, alphaSlope] using
        restartFourDeltaRatioAlphaBranchJet_value_eq_synthetic
          hq haClosed (0 : Fin 2)]
    exact restartFourCriticalAlphaTightRateRatio0_raw
      q hq' a ha h0 hh0 h1 hh1 x0 hx0
  have hr0s : jr0.slope ∈ Icc (-5.329 : ℝ) (-5.327 : ℝ) := by
    simpa [jr0, jq, ja, jh0, jh1, jx0,
      restartFourDeltaRatioAlphaBranchSlopeArithmetic] using
      restartFourDeltaRatioAlphaBranchSlope0_raw
        q hq' a ha alphaSlope hs h0 hh0 h1 hh1 x0 hx0
  have hdr0v : jdr0.value ∈ Icc (12.034217 : ℝ) (12.034219 : ℝ) := by
    rw [show jdr0.value = restartFourDeltaRatioSyntheticAlphaDerivArithmetic
        q a h0 h1 x0 by
      simpa [jdr0, jq, ja, jh0, jh1, jx0, a, h0, h1, x0, alphaSlope] using
        restartFourDeltaRatioAlphaDerivBranchJet_value_eq_synthetic
          hq haClosed (0 : Fin 2)]
    exact restartFourCriticalAlphaTightRateRatioAlpha0_raw
      q hq' a ha h0 hh0 h1 hh1 x0 hx0
  have hdr0s : jdr0.slope ∈ Icc (-23.09 : ℝ) (-23.07 : ℝ) := by
    simpa [jdr0, jq, ja, jh0, jh1, jx0,
      restartFourDeltaRatioAlphaDerivBranchSlopeArithmetic] using
      restartFourDeltaRatioAlphaDerivBranchSlope0_raw
        q hq' a ha alphaSlope hs h0 hh0 h1 hh1 x0 hx0

  have hr1v : jr1.value ∈ Icc (10.245174 : ℝ) (10.245177 : ℝ) := by
    rw [show jr1.value = restartFourDeltaRatioSyntheticArithmetic
        q a h0 h1 x1 by
      simpa [jr1, jq, ja, jh0, jh1, jx1, a, h0, h1, x1, alphaSlope] using
        restartFourDeltaRatioAlphaBranchJet_value_eq_synthetic
          hq haClosed (1 : Fin 2)]
    exact restartFourCriticalAlphaTightRateRatio1_raw
      q hq' a ha h0 hh0 h1 hh1 x1 hx1
  have hr1s : jr1.slope ∈ Icc (3.052 : ℝ) (3.055 : ℝ) := by
    simpa [jr1, jq, ja, jh0, jh1, jx1,
      restartFourDeltaRatioAlphaBranchSlopeArithmetic] using
      restartFourDeltaRatioAlphaBranchSlope1_raw
        q hq' a ha alphaSlope hs h0 hh0 h1 hh1 x1 hx1
  have hdr1v : jdr1.value ∈ Icc (-7.387356 : ℝ) (-7.387353 : ℝ) := by
    rw [show jdr1.value = restartFourDeltaRatioSyntheticAlphaDerivArithmetic
        q a h0 h1 x1 by
      simpa [jdr1, jq, ja, jh0, jh1, jx1, a, h0, h1, x1, alphaSlope] using
        restartFourDeltaRatioAlphaDerivBranchJet_value_eq_synthetic
          hq haClosed (1 : Fin 2)]
    exact restartFourCriticalAlphaTightRateRatioAlpha1_raw
      q hq' a ha h0 hh0 h1 hh1 x1 hx1
  have hdr1s : jdr1.slope ∈ Icc (40.70 : ℝ) (40.73 : ℝ) := by
    simpa [jdr1, jq, ja, jh0, jh1, jx1,
      restartFourDeltaRatioAlphaDerivBranchSlopeArithmetic] using
      restartFourDeltaRatioAlphaDerivBranchSlope1_raw
        q hq' a ha alphaSlope hs h0 hh0 h1 hh1 x1 hx1

  have hn0v : jn0.value ∈ Icc (-664.65721 : ℝ) (-664.65720 : ℝ) := by
    rw [show jn0.value = restartFourDirectNormalPlusArithmetic q a x0 by
      simp [jn0, jq, ja, jx0]]
    convert restartFourCriticalAlphaQTightNormalValue0_raw
      q hq' a ha x0 hx0 using 1 <;> norm_num
  have hn1v : jn1.value ∈ Icc (0.0770325 : ℝ) (0.0770326 : ℝ) := by
    rw [show jn1.value = restartFourDirectNormalPlusArithmetic q a x1 by
      simp [jn1, jq, ja, jx1]]
    convert restartFourCriticalAlphaQTightNormalValue1_raw
      q hq' a ha x1 hx1 using 1 <;> norm_num
  have hdn0v : jdn0.value ∈ Icc (559.93575 : ℝ) (559.93576 : ℝ) := by
    rw [show jdn0.value = restartFourDirectNormalPlusAlphaDeriv q a x0 by
      simp [jdn0, jq, ja, jx0]]
    convert restartFourCriticalAlphaTightNormalAlphaPartial0_raw
      q hq' a ha x0 hx0 using 1 <;> norm_num
  have hdn1v : jdn1.value ∈ Icc (0.1982059 : ℝ) (0.1982060 : ℝ) := by
    rw [show jdn1.value = restartFourDirectNormalPlusAlphaDeriv q a x1 by
      simp [jdn1, jq, ja, jx1]]
    convert restartFourCriticalAlphaTightNormalAlphaPartial1_raw
      q hq' a ha x1 hx1 using 1 <;> norm_num
  have hn0s : jn0.slope ∈ Icc (-235.965 : ℝ) (-235.953 : ℝ) := by
    simpa [jn0, jq, ja, jx0, restartFourCriticalSpectralCellJets,
      a, alphaSlope, x0] using hprimitive.1
  have hn1s : jn1.slope ∈ Icc (-0.047719 : ℝ) (-0.047716 : ℝ) := by
    simpa [jn1, jq, ja, jx1, restartFourCriticalSpectralCellJets,
      a, alphaSlope, x1] using hprimitive.2.1
  have hdn0s : jdn0.slope ∈ Icc (1218.614 : ℝ) (1218.646 : ℝ) := by
    simpa [jdn0, jq, ja, jx0, restartFourCriticalSpectralCellJets,
      a, alphaSlope, x0] using hprimitive.2.2.1
  have hdn1s : jdn1.slope ∈ Icc (-0.389461 : ℝ) (-0.389450 : ℝ) := by
    simpa [jdn1, jq, ja, jx1, restartFourCriticalSpectralCellJets,
      a, alphaSlope, x1] using hprimitive.2.2.2.1

  have hkp0eq : jkp0.value =
      restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x0 := by
    calc
      jkp0.value = restartFourPDiagonalKernelAlphaQuotientArithmetic
          q a h0 h1 x0 := by
        simpa [jkp0, jq, ja, jh0, jh1, jx0] using
          restartFourPDiagonalKernelAlphaBranchJet_value_eq_quotient
            jq ja jh0 jh1 jx0
      _ = _ := by
        simpa [a, h0, h1, x0] using
          restartFourPDiagonalKernelAlphaQuotient_eq_synthetic
            hq haClosed (0 : Fin 2)
  have hkp0v : jkp0.value ∈ Icc (3447.3889 : ℝ) (3447.3891 : ℝ) := by
    rw [hkp0eq]
    exact restartFourCriticalAlphaTightPDiagonalAlpha0_raw
      q hq' a ha h0 hh0 h1 hh1 x0 hx0
  have hkp0s : jkp0.slope ∈ Icc (-2499 : ℝ) (-2495 : ℝ) := by
    simpa [jkp0, jq, ja, jh0, jh1, jx0,
      restartFourPDiagonalKernelAlphaBranchSlopeArithmetic] using
      restartFourPDiagonalKernelAlphaBranchSlope0_raw
        q hq' a ha alphaSlope hs h0 hh0 h1 hh1 x0 hx0
  have hkq0eq : jkq0.value =
      restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x0 := by
    calc
      jkq0.value = restartFourQDiagonalKernelAlphaQuotientArithmetic
          q a h0 h1 x0 := by
        simpa [jkq0, jq, ja, jh0, jh1, jx0] using
          restartFourQDiagonalKernelAlphaBranchJet_value_eq_quotient
            jq ja jh0 jh1 jx0
      _ = _ := by
        simpa [a, h0, h1, x0] using
          restartFourQDiagonalKernelAlphaQuotient_eq_synthetic
            hq haClosed (0 : Fin 2)
  have hkq0v : jkq0.value ∈ Icc (-0.761007 : ℝ) (-0.7610064 : ℝ) := by
    rw [hkq0eq]
    exact restartFourCriticalAlphaTightQDiagonalAlpha0_raw
      q hq' a ha h0 hh0 h1 hh1 x0 hx0
  have hkq0s : jkq0.slope ∈ Icc (-0.226 : ℝ) (-0.225 : ℝ) := by
    simpa [jkq0, jq, ja, jh0, jh1, jx0,
      restartFourQDiagonalKernelAlphaBranchSlopeArithmetic] using
      restartFourQDiagonalKernelAlphaBranchSlope0_raw
        q hq' a ha alphaSlope hs h0 hh0 h1 hh1 x0 hx0

  have hkp1eq : jkp1.value =
      restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x1 := by
    calc
      jkp1.value = restartFourPDiagonalKernelAlphaQuotientArithmetic
          q a h0 h1 x1 := by
        simpa [jkp1, jq, ja, jh0, jh1, jx1] using
          restartFourPDiagonalKernelAlphaBranchJet_value_eq_quotient
            jq ja jh0 jh1 jx1
      _ = _ := by
        simpa [a, h0, h1, x1] using
          restartFourPDiagonalKernelAlphaQuotient_eq_synthetic
            hq haClosed (1 : Fin 2)
  have hkp1v : jkp1.value ∈ Icc (1.0515973 : ℝ) (1.0515979 : ℝ) := by
    rw [hkp1eq]
    exact restartFourCriticalAlphaTightPDiagonalAlpha1_raw
      q hq' a ha h0 hh0 h1 hh1 x1 hx1
  have hkp1s : jkp1.slope ∈ Icc (-0.207 : ℝ) (-0.206 : ℝ) := by
    simpa [jkp1, jq, ja, jh0, jh1, jx1,
      restartFourPDiagonalKernelAlphaBranchSlopeArithmetic] using
      restartFourPDiagonalKernelAlphaBranchSlope1_raw
        q hq' a ha alphaSlope hs h0 hh0 h1 hh1 x1 hx1
  have hkq1eq : jkq1.value =
      restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x1 := by
    calc
      jkq1.value = restartFourQDiagonalKernelAlphaQuotientArithmetic
          q a h0 h1 x1 := by
        simpa [jkq1, jq, ja, jh0, jh1, jx1] using
          restartFourQDiagonalKernelAlphaBranchJet_value_eq_quotient
            jq ja jh0 jh1 jx1
      _ = _ := by
        simpa [a, h0, h1, x1] using
          restartFourQDiagonalKernelAlphaQuotient_eq_synthetic
            hq haClosed (1 : Fin 2)
  have hkq1v : jkq1.value ∈ Icc (-1591.0061 : ℝ) (-1591.0058 : ℝ) := by
    rw [hkq1eq]
    exact restartFourCriticalAlphaTightQDiagonalAlpha1_raw
      q hq' a ha h0 hh0 h1 hh1 x1 hx1
  have hkq1s : jkq1.slope ∈ Icc (-2002 : ℝ) (-1991 : ℝ) := by
    simpa [jkq1, jq, ja, jh0, jh1, jx1,
      restartFourQDiagonalKernelAlphaBranchSlopeArithmetic] using
      restartFourQDiagonalKernelAlphaBranchSlope1_raw
        q hq' a ha alphaSlope hs h0 hh0 h1 hh1 x1 hx1

  have hkp01eq : jkp01.value =
      restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x0 x1 := by
    calc
      jkp01.value = restartFourPOffDiagonalKernelAlphaQuotientArithmetic
          q a h0 h1 x0 x1 := by
        simpa [jkp01, jq, ja, jh0, jh1, jx0, jx1] using
          restartFourPOffDiagonalKernelAlphaBranchJet_value_eq_quotient
            jq ja jh0 jh1 jx0 jx1
      _ = _ := by
        simpa [a, h0, h1, x0, x1] using
          restartFourPOffDiagonalKernelAlphaQuotient_eq_synthetic
            hq haClosed (0 : Fin 2) (1 : Fin 2)
  have hkp01v : jkp01.value ∈ Icc (3.1550252 : ℝ) (3.1550257 : ℝ) := by
    rw [hkp01eq]
    exact restartFourCriticalAlphaTightPOffDiagonalAlpha_raw
      q hq' a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkp01s : jkp01.slope ∈ Icc (-1.139 : ℝ) (-1.136 : ℝ) := by
    simpa [jkp01, jq, ja, jh0, jh1, jx0, jx1,
      restartFourPOffDiagonalKernelAlphaBranchSlopeArithmetic] using
      restartFourPOffDiagonalKernelAlphaBranchSlope01_raw
        q hq' a ha alphaSlope hs h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkp01st : jkp01.slope ∈ Icc (-1.1378 : ℝ) (-1.1373 : ℝ) := by
    simpa [jkp01, jq, ja, jh0, jh1, jx0, jx1,
      restartFourPOffDiagonalKernelAlphaBranchSlopeArithmetic] using
      restartFourPOffDiagonalKernelAlphaBranchSlope01_tight_raw
        q hq' a ha alphaSlope hs h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkq01eq : jkq01.value =
      restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x0 x1 := by
    calc
      jkq01.value = restartFourQOffDiagonalKernelAlphaQuotientArithmetic
          q a h0 h1 x0 x1 := by
        simpa [jkq01, jq, ja, jh0, jh1, jx0, jx1] using
          restartFourQOffDiagonalKernelAlphaBranchJet_value_eq_quotient
            jq ja jh0 jh1 jx0 jx1
      _ = _ := by
        simpa [a, h0, h1, x0, x1] using
          restartFourQOffDiagonalKernelAlphaQuotient_eq_synthetic
            hq haClosed (0 : Fin 2) (1 : Fin 2)
  have hkq01v : jkq01.value ∈ Icc (-2.5772894 : ℝ) (-2.5772889 : ℝ) := by
    rw [hkq01eq]
    exact restartFourCriticalAlphaTightQOffDiagonalAlpha_raw
      q hq' a ha h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkq01s : jkq01.slope ∈ Icc (3.873 : ℝ) (3.875 : ℝ) := by
    simpa [jkq01, jq, ja, jh0, jh1, jx0, jx1,
      restartFourQOffDiagonalKernelAlphaBranchSlopeArithmetic] using
      restartFourQOffDiagonalKernelAlphaBranchSlope01_raw
        q hq' a ha alphaSlope hs h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkq01st : jkq01.slope ∈ Icc (3.8735 : ℝ) (3.8742 : ℝ) := by
    simpa [jkq01, jq, ja, jh0, jh1, jx0, jx1,
      restartFourQOffDiagonalKernelAlphaBranchSlopeArithmetic] using
      restartFourQOffDiagonalKernelAlphaBranchSlope01_tight_raw
        q hq' a ha alphaSlope hs h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkpSwap : jkp10 = jkp01 := by
    simpa [jkp10, jkp01] using
      (restartFourPOffDiagonalKernelAlphaBranchJet_swap
        jq ja jh0 jh1 jx0 jx1).symm
  have hkqSwap : jkq10 = jkq01 := by
    simpa [jkq10, jkq01] using
      (restartFourQOffDiagonalKernelAlphaBranchJet_swap
        jq ja jh0 jh1 jx0 jx1).symm

  have hc00 :
      (restartFourCriticalTangentAlphaDiagonalCellJet hb q 0).slope ∈
        Icc (38430 : ℝ) (38640 : ℝ) := by
    change (restartFourTangentRateDiagonalAlphaScalarCellJet
      jp0 jr0 jdr0 jn0 jdn0 jkp0 jkq0).slope ∈ _
    simpa [restartFourTangentRateDiagonalAlphaScalarCellSlopeArithmetic] using
      restartFourTangentRateAlphaBranchCellSlope00_raw
        jp0.value hp0v jp0.slope hp0s
        jr0.value hr0v jr0.slope hr0s
        jdr0.value hdr0v jdr0.slope hdr0s
        jn0.value hn0v jn0.slope hn0s
        jdn0.value hdn0v jdn0.slope hdn0s
        jkp0.value hkp0v jkp0.slope hkp0s
        jkq0.value hkq0v jkq0.slope hkq0s
  have hc01 :
      (restartFourCriticalTangentAlphaOffDiagonalCellJet hb q 0 1).slope ∈
        Icc (18.88 : ℝ) (18.95 : ℝ) := by
    change (restartFourTangentRateOffDiagonalAlphaScalarCellJet
      jp1 jp0 jr0 jdr0 jn1 jdn1 jkp10 jkq10).slope ∈ _
    have hkp10v := hkp01v
    have hkp10s := hkp01s
    have hkq10v := hkq01v
    have hkq10s := hkq01s
    rw [← hkpSwap] at hkp10v hkp10s
    rw [← hkqSwap] at hkq10v hkq10s
    simpa [restartFourTangentRateOffDiagonalAlphaScalarCellSlopeArithmetic] using
      restartFourTangentRateAlphaBranchCellSlope01_raw
        jp1.value hp1v jp1.slope hp1s jp0.value hp0v jp0.slope hp0s
        jr0.value hr0v jr0.slope hr0s
        jdr0.value hdr0v jdr0.slope hdr0s
        jn1.value hn1v jn1.slope hn1s
        jdn1.value hdn1v jdn1.slope hdn1s
        jkp10.value hkp10v jkp10.slope hkp10s
        jkq10.value hkq10v jkq10.slope hkq10s
  have hc10 :
      (restartFourCriticalTangentAlphaOffDiagonalCellJet hb q 1 0).slope ∈
        Icc (-219180 : ℝ) (-218970 : ℝ) := by
    change (restartFourTangentRateOffDiagonalAlphaScalarCellJet
      jp0 jp1 jr1 jdr1 jn0 jdn0 jkp01 jkq01).slope ∈ _
    simpa [restartFourTangentRateOffDiagonalAlphaScalarCellSlopeArithmetic] using
      restartFourTangentRateAlphaBranchCellSlope10_raw
        jp0.value hp0v jp0.slope hp0s jp1.value hp1v jp1.slope hp1s
        jr1.value hr1v jr1.slope hr1s
        jdr1.value hdr1v jdr1.slope hdr1s
        jn0.value hn0v jn0.slope hn0s
        jdn0.value hdn0v jdn0.slope hdn0s
        jkp01.value hkp01v jkp01.slope hkp01st
        jkq01.value hkq01v jkq01.slope hkq01st
  have hc11 :
      (restartFourCriticalTangentAlphaDiagonalCellJet hb q 1).slope ∈
        Icc (4.27 : ℝ) (4.35 : ℝ) := by
    change (restartFourTangentRateDiagonalAlphaScalarCellJet
      jp1 jr1 jdr1 jn1 jdn1 jkp1 jkq1).slope ∈ _
    simpa [restartFourTangentRateDiagonalAlphaScalarCellSlopeArithmetic] using
      restartFourTangentRateAlphaBranchCellSlope11_raw
        jp1.value hp1v jp1.slope hp1s
        jr1.value hr1v jr1.slope hr1s
        jdr1.value hdr1v jdr1.slope hdr1s
        jn1.value hn1v jn1.slope hn1s
        jdn1.value hdn1v jdn1.slope hdn1s
        jkp1.value hkp1v jkp1.slope hkp1s
        jkq1.value hkq1v jkq1.slope hkq1s

  have hta00 : (restartFourCriticalSpectralCellJets hb q).ta00.slope ∈
      Icc (38430 : ℝ) (38640 : ℝ) := by
    rw [show (restartFourCriticalSpectralCellJets hb q).ta00.slope =
        restartFourTangentRateAlphaCriticalBranchDerivArithmetic hb q 0 0 by rfl]
    rw [← restartFourCriticalTangentAlphaDiagonalCellJet_slope_eq hb hq 0]
    exact hc00
  have hta01 : (restartFourCriticalSpectralCellJets hb q).ta01.slope ∈
      Icc (18.88 : ℝ) (18.95 : ℝ) := by
    rw [show (restartFourCriticalSpectralCellJets hb q).ta01.slope =
        restartFourTangentRateAlphaCriticalBranchDerivArithmetic hb q 0 1 by rfl]
    rw [← restartFourCriticalTangentAlphaOffDiagonalCellJet_slope_eq
      hb hq (h := (0 : Fin 2)) (g := (1 : Fin 2)) (by decide)]
    exact hc01
  have hta10 : (restartFourCriticalSpectralCellJets hb q).ta10.slope ∈
      Icc (-219180 : ℝ) (-218970 : ℝ) := by
    rw [show (restartFourCriticalSpectralCellJets hb q).ta10.slope =
        restartFourTangentRateAlphaCriticalBranchDerivArithmetic hb q 1 0 by rfl]
    rw [← restartFourCriticalTangentAlphaOffDiagonalCellJet_slope_eq
      hb hq (h := (1 : Fin 2)) (g := (0 : Fin 2)) (by decide)]
    exact hc10
  have hta11 : (restartFourCriticalSpectralCellJets hb q).ta11.slope ∈
      Icc (4.27 : ℝ) (4.35 : ℝ) := by
    rw [show (restartFourCriticalSpectralCellJets hb q).ta11.slope =
        restartFourTangentRateAlphaCriticalBranchDerivArithmetic hb q 1 1 by rfl]
    rw [← restartFourCriticalTangentAlphaDiagonalCellJet_slope_eq hb hq 1]
    exact hc11
  exact ⟨hta00, hta01, hta10, hta11⟩

end

end ProofProject
