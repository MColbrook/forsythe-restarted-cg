module

public import ProofProject.RestartFourSpectralCertificates

@[expose] public section


/-!
# Exact external-node bridge for restart-four tangent cells

This module connects the coefficient-level synthetic sextic used by the
spectral certificates to the specified tangent construction.  Numerical
certification remains in `RestartFourSpectralCertificates`.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

lemma restartFourDeltaSynthetic_hasDerivAt
    (q h0 h1 z : ℝ) :
    HasDerivAt (fun t ↦ restartFourDeltaSyntheticArithmetic q h0 h1 t)
      (restartFourDeltaSyntheticZDerivArithmetic q h0 h1 z) z := by
  let g7 : ℝ := 1
  let g6 := restartFourFCoeff7 q + h0 * g7
  let g5 := restartFourFCoeff6 q + h0 * g6
  let g4 := restartFourFCoeff5 q + h0 * g5
  let g3 := restartFourFCoeff4 q + h0 * g4
  let g2 := restartFourFCoeff3 q + h0 * g3
  let g1 := restartFourFCoeff2 q + h0 * g2
  let d6 := g7
  let d5 := g6 + h1 * d6
  let d4 := g5 + h1 * d5
  let d3 := g4 + h1 * d4
  let d2 := g3 + h1 * d3
  let d1 := g2 + h1 * d2
  let d0 := g1 + h1 * d1
  have hbase : HasDerivAt (fun t : ℝ ↦ d6 * t + d5) d6 z :=
    by simpa using ((hasDerivAt_id z).const_mul d6).add_const d5
  have h4 := (hbase.mul (hasDerivAt_id z)).add_const d4
  have h3 := (h4.mul (hasDerivAt_id z)).add_const d3
  have h2 := (h3.mul (hasDerivAt_id z)).add_const d2
  have h1' := (h2.mul (hasDerivAt_id z)).add_const d1
  have h0' := (h1'.mul (hasDerivAt_id z)).add_const d0
  refine (h0'.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    simp [restartFourDeltaSyntheticArithmetic, g7, g6, g5, g4, g3,
      g2, g1, d6, d5, d4, d3, d2, d1, d0, Pi.mul_apply]
  · simp [restartFourDeltaSyntheticZDerivArithmetic,
      g7, g6, g5, g4, g3, g2, g1, d6, d5, d4, d3, d2, d1,
      d0, Pi.mul_apply]
    ring

lemma restartFourDeltaSynthetic_eventuallyEq_scalar
    {q x : ℝ} (hq : q ∈ restartFourQInterval)
    (hx0 : x ≠ restartFourMinusRootBranch q 2)
    (hx1 : x ≠ restartFourMinusRootBranch q 5) :
    (fun z ↦ restartFourDeltaSyntheticArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) z) =ᶠ[nhds x]
      restartFourDeltaScalar q := by
  filter_upwards [eventually_ne_nhds hx0, eventually_ne_nhds hx1] with z hz0 hz1
  have hs := restartFourDeltaSynthetic_eq_quotientArithmetic hq
    (mul_ne_zero (sub_ne_zero.mpr hz0) (sub_ne_zero.mpr hz1))
  have hd := restartFourDeltaScalar_eq_quotientArithmetic hq
    (mul_ne_zero (sub_ne_zero.mpr hz0) (sub_ne_zero.mpr hz1))
  exact hs.trans hd.symm

lemma restartFourDeltaScalar_hasDerivAt_synthetic
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    HasDerivAt (restartFourDeltaScalar q)
      (restartFourDeltaSyntheticZDerivArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g))
      (restartFourExternalScalar q g) := by
  have hx0 : restartFourExternalScalar q g ≠
      restartFourMinusRootBranch q 2 := by
    have hh := restartFourCritical_removedZero_mem hq
    fin_cases g
    · have hx := restartFourCritical_externalZero_mem hq
      norm_num at hx hh ⊢
      linarith
    · have hx := restartFourCritical_externalOne_mem hq
      norm_num at hx hh ⊢
      linarith
  have hx1 : restartFourExternalScalar q g ≠
      restartFourMinusRootBranch q 5 := by
    have hh := restartFourCritical_removedOne_mem hq
    fin_cases g
    · have hx := restartFourCritical_externalZero_mem hq
      norm_num at hx hh ⊢
      linarith
    · have hx := restartFourCritical_externalOne_mem hq
      norm_num at hx hh ⊢
      linarith
  exact (restartFourDeltaSynthetic_hasDerivAt q
    (restartFourMinusRootBranch q 2)
    (restartFourMinusRootBranch q 5)
    (restartFourExternalScalar q g)).congr_of_eventuallyEq
      (restartFourDeltaSynthetic_eventuallyEq_scalar hq hx0 hx1).symm

lemma restartFourKP_eval_external_eq_derivative
    (q a : ℝ) (g : Fin 2) :
    (restartFourKP restartFourRootSkeleton q a g).eval
        (restartFourExternalScalar q g) =
      (restartFourUP restartFourRootSkeleton q a).eval
          (restartFourExternalScalar q g) *
          restartFourP.derivative.eval (restartFourExternalScalar q g) -
        (restartFourUP restartFourRootSkeleton q a).derivative.eval
          (restartFourExternalScalar q g) *
          restartFourP.eval (restartFourExternalScalar q g) := by
  let x := restartFourExternalScalar q g
  have h := congrArg Polynomial.derivative
    (restartFourKP_identity restartFourRootSkeleton q a g)
  have he := congrArg (fun p : Polynomial ℝ ↦ p.eval x) h
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_zero, one_mul, zero_mul, add_zero] at he
  change (restartFourKP restartFourRootSkeleton q a g).eval x = _
  simpa [x, restartFourExternalScalar, restartFourExternalRoot,
    restartFourRootSkeleton, mul_comm] using he

lemma restartFourKQ_eval_external_eq_derivative
    (q a : ℝ) (g : Fin 2) :
    (restartFourKQ restartFourRootSkeleton q a g).eval
        (restartFourExternalScalar q g) =
      (restartFourUQ restartFourRootSkeleton q a).eval
          (restartFourExternalScalar q g) *
          (restartFourQ q).derivative.eval (restartFourExternalScalar q g) -
        (restartFourUQ restartFourRootSkeleton q a).derivative.eval
          (restartFourExternalScalar q g) *
          (restartFourQ q).eval (restartFourExternalScalar q g) := by
  let x := restartFourExternalScalar q g
  have h := congrArg Polynomial.derivative
    (restartFourKQ_identity restartFourRootSkeleton q a g)
  have he := congrArg (fun p : Polynomial ℝ ↦ p.eval x) h
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_zero, one_mul, zero_mul, add_zero] at he
  change (restartFourKQ restartFourRootSkeleton q a g).eval x = _
  simpa [x, restartFourExternalScalar, restartFourExternalRoot,
    restartFourRootSkeleton, mul_comm] using he

lemma monicQuadratic_dividedDifference_hasDerivAt
    {A : Polynomial ℝ} (hA : IsMonicOfDegree A 2)
    {a x : ℝ} (hxa : x ≠ a) :
    HasDerivAt (fun z ↦ (A.eval z - A.eval a) / (z - a)) 1 x := by
  let sx := (A.eval x - A.eval a) / (x - a)
  have hlin : HasDerivAt (fun z : ℝ ↦ sx + (z - x)) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const x).const_add sx
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hxa] with z hza
  have hquad := monicQuadratic_secondDividedDifference hA hza hxa
  dsimp only [sx]
  linarith

lemma restartFourPReducedBase_hasDerivAt
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    let x := restartFourExternalScalar q g
    HasDerivAt
      (fun z ↦ restartFourReducedBase
        (restartFourDeltaScalar q a) (restartFourPScalar a)
        (restartFourDeltaScalar q z) (restartFourPScalar z) a z)
      (restartFourReducedBaseZDerivArithmetic
        (restartFourDeltaScalar q a) (restartFourPScalar a)
        (restartFourPArithmeticDeriv a)
        (restartFourDeltaScalar q x)
        (restartFourDeltaSyntheticZDerivArithmetic q
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5) x)
        (restartFourPScalar x) (restartFourPArithmeticDeriv x) a x) x := by
  dsimp only
  let x := restartFourExternalScalar q g
  let da := restartFourDeltaScalar q a
  let ra := restartFourPScalar a
  have hxane : x ≠ a := restartFourExternalScalar_ne_alpha hq ha g
  have hdelta := restartFourDeltaScalar_hasDerivAt_synthetic hq g
  have hr : HasDerivAt restartFourPScalar
      (restartFourPArithmeticDeriv x) x := by
    refine (restartFourPArithmeticValue_hasDerivAt x).congr_of_eventuallyEq ?_
    filter_upwards [] with z
    exact restartFourPScalar_eq_arithmetic z
  have hnum := (hr.const_mul (da / ra)).sub hdelta
  have hden : HasDerivAt (fun z : ℝ ↦ restartFourC * (z - a))
      restartFourC x := by
    simpa [mul_comm] using ((hasDerivAt_id x).sub_const a).const_mul restartFourC
  have hquot := hnum.div hden
    (mul_ne_zero (by norm_num [restartFourC]) (sub_ne_zero.mpr hxane))
  refine (hquot.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with z
    rfl
  · simp only [restartFourReducedBaseZDerivArithmetic, da, ra, x,
      Pi.mul_apply, Pi.sub_apply]

lemma restartFourQReducedBase_hasDerivAt
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    let x := restartFourExternalScalar q g
    HasDerivAt
      (fun z ↦ restartFourReducedBase
        (restartFourDeltaScalar q a) (restartFourQScalar q a)
        (restartFourDeltaScalar q z) (restartFourQScalar q z) a z)
      (restartFourReducedBaseZDerivArithmetic
        (restartFourDeltaScalar q a) (restartFourQScalar q a)
        (restartFourQArithmeticDeriv q a)
        (restartFourDeltaScalar q x)
        (restartFourDeltaSyntheticZDerivArithmetic q
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5) x)
        (restartFourQScalar q x) (restartFourQArithmeticDeriv q x) a x) x := by
  dsimp only
  let x := restartFourExternalScalar q g
  let da := restartFourDeltaScalar q a
  let ra := restartFourQScalar q a
  have hxane : x ≠ a := restartFourExternalScalar_ne_alpha hq ha g
  have hdelta := restartFourDeltaScalar_hasDerivAt_synthetic hq g
  have hr : HasDerivAt (restartFourQScalar q)
      (restartFourQArithmeticDeriv q x) x := by
    refine (restartFourQArithmeticValue_hasDerivAt q x).congr_of_eventuallyEq ?_
    filter_upwards [] with z
    exact restartFourQScalar_eq_arithmetic q z
  have hnum := (hr.const_mul (da / ra)).sub hdelta
  have hden : HasDerivAt (fun z : ℝ ↦ restartFourC * (z - a))
      restartFourC x := by
    simpa [mul_comm] using ((hasDerivAt_id x).sub_const a).const_mul restartFourC
  have hquot := hnum.div hden
    (mul_ne_zero (by norm_num [restartFourC]) (sub_ne_zero.mpr hxane))
  refine (hquot.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with z
    rfl
  · simp only [restartFourReducedBaseZDerivArithmetic, da, ra, x,
      Pi.mul_apply, Pi.sub_apply]

end

end ProofProject
