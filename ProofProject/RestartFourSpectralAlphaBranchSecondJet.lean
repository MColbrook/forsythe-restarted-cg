module

public import ProofProject.RestartFourSpectralAlphaSecondJet

@[expose] public section


/-!
# The mixed tangent derivatives on the critical restart-four branch

This module specializes the exact alpha-partial jet to the implicit critical
alpha branch and the four moving roots.  The scalar expression is kept
separate from the branch wrapper so it can later be certified on a small box.
-/

namespace ProofProject

noncomputable section

open Filter Set
open RestartFourScalarJet

def restartFourTangentRatePlusAlphaDirectionalArithmetic
    (q a h0 h1 x y alphaSlope h0Slope h1Slope xSlope ySlope : ℝ) : ℝ :=
  (restartFourTangentRatePlusAlphaDerivJet
    ⟨q, 1⟩ ⟨a, alphaSlope⟩
    ⟨h0, h0Slope⟩ ⟨h1, h1Slope⟩
    ⟨x, xSlope⟩ ⟨y, ySlope⟩
    (restartFourDeltaPlusJet
      ⟨h0, h0Slope⟩ ⟨h1, h1Slope⟩ ⟨y, ySlope⟩)).slope

def restartFourTangentRateAlphaCriticalBranchDerivArithmetic
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) (h g : Fin 2) : ℝ :=
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x := restartFourExternalScalar q g
  let y := restartFourExternalScalar q h
  restartFourTangentRatePlusAlphaDirectionalArithmetic q
    (restartFourCriticalAlpha hb q) h0 h1 x y
    (deriv (restartFourCriticalAlpha hb) q)
    (restartFourMinusRootQDerivArithmetic h0)
    (restartFourMinusRootQDerivArithmetic h1)
    (restartFourPlusRootQDerivArithmetic x)
    (restartFourPlusRootQDerivArithmetic y)

def restartFourTangentRateAlpha00CriticalBranchDerivArithmetic
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) : ℝ :=
  restartFourTangentRateAlphaCriticalBranchDerivArithmetic hb q 0 0

def restartFourTangentRateAlpha01CriticalBranchDerivArithmetic
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) : ℝ :=
  restartFourTangentRateAlphaCriticalBranchDerivArithmetic hb q 0 1

def restartFourTangentRateAlpha10CriticalBranchDerivArithmetic
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) : ℝ :=
  restartFourTangentRateAlphaCriticalBranchDerivArithmetic hb q 1 0

def restartFourTangentRateAlpha11CriticalBranchDerivArithmetic
    (hb : RestartFourCriticalAlphaBounds) (q : ℝ) : ℝ :=
  restartFourTangentRateAlphaCriticalBranchDerivArithmetic hb q 1 1

theorem restartFourTangentRatePlusAlphaCriticalBranch_hasDerivAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (h g : Fin 2) :
    HasDerivAt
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
      (restartFourTangentRateAlphaCriticalBranchDerivArithmetic hb q h g) q := by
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
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have haClosed : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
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
  have hjx : jx.RealizesAt
      (fun t ↦ restartFourExternalScalar t g) q := by
    simpa [jx, x, restartFourExternalScalar] using
      realizesAt_mk (restartFourPlusRootBranch_hasDerivAt hq
        (restartFourExternalIndex g))
  have hjy : jy.RealizesAt
      (fun t ↦ restartFourExternalScalar t h) q := by
    simpa [jy, y, restartFourExternalScalar] using
      realizesAt_mk (restartFourPlusRootBranch_hasDerivAt hq
        (restartFourExternalIndex h))
  have hdena : (a - h0) * (a - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num [restartFourAlphaInterval] at haClosed hh0 hh1 ⊢ <;> linarith
  have hdenx : (x - h0) * (x - h1) ≠ 0 := by
    fin_cases g
    · have hx := restartFourCritical_externalZero_mem hq
      apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
        norm_num [x] at hx hh0 hh1 ⊢ <;> linarith
    · have hx := restartFourCritical_externalOne_mem hq
      apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
        norm_num [x] at hx hh0 hh1 ⊢ <;> linarith
  have hdeny : (y - h0) * (y - h1) ≠ 0 := by
    fin_cases h
    · have hy := restartFourCritical_externalZero_mem hq
      apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
        norm_num [y] at hy hh0 hh1 ⊢ <;> linarith
    · have hy := restartFourCritical_externalOne_mem hq
      apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
        norm_num [y] at hy hh0 hh1 ⊢ <;> linarith
  have hden0 : ((0 : ℝ) - h0) * ((0 : ℝ) - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num at hh0 hh1 ⊢ <;> linarith
  have hden1 : ((1 : ℝ) - h0) * ((1 : ℝ) - h1) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num at hh0 hh1 ⊢ <;> linarith
  have hpa := restartFourPArithmetic_alpha_ne_zero haClosed
  have hqa := restartFourQArithmetic_alpha_ne_zero hq haClosed
  have hxa : x ≠ a := by
    simpa [x, a] using restartFourExternalScalar_ne_alpha hq haClosed g
  have hzeroa : (0 : ℝ) ≠ a := by
    norm_num [restartFourAlphaInterval] at haClosed ⊢
    linarith
  have honea : (1 : ℝ) ≠ a := by
    norm_num [restartFourAlphaInterval] at haClosed ⊢
    linarith
  have hxzero : x ≠ 0 := by
    fin_cases g
    · have hx := restartFourCritical_externalZero_mem hq
      norm_num [x] at hx ⊢
      linarith
    · have hx := restartFourCritical_externalOne_mem hq
      norm_num [x] at hx ⊢
      linarith
  have hxone : x ≠ 1 := by
    fin_cases g
    · have hx := restartFourCritical_externalZero_mem hq
      norm_num [x] at hx ⊢
      linarith
    · have hx := restartFourCritical_externalOne_mem hq
      norm_num [x] at hx ⊢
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
  have hjdy := restartFourDeltaPlusJet_realizesAt hjh0 hjh1 hjy hdeny
  have hj := restartFourTangentRatePlusAlphaDerivJet_realizesAt
    hjq hja hjh0 hjh1 hjx hjy hjdy
    hdena hdenx hden0 hden1 hpa hqa hxa hzeroa honea
    hxzero hxone hd0ne hd1ne
  simpa [restartFourTangentRateAlphaCriticalBranchDerivArithmetic,
    restartFourTangentRatePlusAlphaDirectionalArithmetic,
    jq, ja, jh0, jh1, jx, jy, a, h0, h1, x, y] using hj.1

theorem restartFourDirectTangentRateAlphaCriticalBranch_eq_explicit
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (h g : Fin 2) :
    deriv (fun a ↦ restartFourDirectTangentRate q a h g)
        (restartFourCriticalAlpha hb q) =
      restartFourTangentRatePlusAlphaDerivArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q h)) := by
  exact restartFourDirectTangentRate_alphaDeriv_eq_plusArithmetic hq
    (restartFourCriticalAlpha_mem_interior hb hq) h g

theorem restartFourDirectTangentRateAlphaCriticalBranch_hasDerivWithinAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (h g : Fin 2) :
    HasDerivWithinAt
      (fun t ↦ deriv (fun a ↦ restartFourDirectTangentRate t a h g)
        (restartFourCriticalAlpha hb t))
      (restartFourTangentRateAlphaCriticalBranchDerivArithmetic hb q h g)
      restartFourQInterval q := by
  refine (restartFourTangentRatePlusAlphaCriticalBranch_hasDerivAt hb hq h g)
    |>.hasDerivWithinAt.congr_of_mem ?_ hq
  intro t ht
  exact restartFourDirectTangentRateAlphaCriticalBranch_eq_explicit
    hb ht h g

theorem restartFourDirectTangentRateAlphaCriticalBranch_hasDerivAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ}
    (hq : q ∈ Ioo restartFourQLowerEndpoint restartFourQUpperEndpoint)
    (h g : Fin 2) :
    HasDerivAt
      (fun t ↦ deriv (fun a ↦ restartFourDirectTangentRate t a h g)
        (restartFourCriticalAlpha hb t))
      (restartFourTangentRateAlphaCriticalBranchDerivArithmetic hb q h g) q := by
  have hqClosed : q ∈ restartFourQInterval := by
    simpa [restartFourQInterval, restartFourQLowerEndpoint,
      restartFourQUpperEndpoint] using ⟨hq.1.le, hq.2.le⟩
  refine (restartFourTangentRatePlusAlphaCriticalBranch_hasDerivAt
    hb hqClosed h g).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hq] with t ht
  have htClosed : t ∈ restartFourQInterval := by
    simpa [restartFourQInterval, restartFourQLowerEndpoint,
      restartFourQUpperEndpoint] using ⟨ht.1.le, ht.2.le⟩
  exact restartFourDirectTangentRateAlphaCriticalBranch_eq_explicit
    hb htClosed h g

end

end ProofProject
