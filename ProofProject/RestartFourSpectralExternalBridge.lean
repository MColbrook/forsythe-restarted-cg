module

public import ProofProject.RestartFourExternalTangentBridge

@[expose] public section


/-!
# Exact external-node reduction for the restart-four spectral cells

This file identifies the diagonal and off-diagonal cells used
by the retained interval certificates with the tangent-rate brackets in the
specified algebraic construction.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology

set_option maxHeartbeats 5000000

lemma restartFourEndpointNumeratorLinearArithmetic_eq_VH_eval
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) (y : ℝ) :
    restartFourEndpointNumeratorLinearArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) y =
      (restartFourVH restartFourRootSkeleton q a g).eval y := by
  have ht := restartFourDirectTangentVector_eq_constructed hq ha g
  have hzero := congrFun ht (1 : Fin 3)
  have hone := congrFun ht (2 : Fin 3)
  change restartFourDirectNumeratorValue q a g 0 /
      restartFourDeltaScalar q 0 =
        (restartFourVH restartFourRootSkeleton q a g).coeff 0 at hzero
  change restartFourDirectNumeratorValue q a g 1 /
        restartFourDeltaScalar q 1 -
      restartFourDirectNumeratorValue q a g 0 /
        restartFourDeltaScalar q 0 =
        (restartFourVH restartFourRootSkeleton q a g).coeff 1 at hone
  rw [restartFourDirectNumeratorValue_zero_eq_plusArithmetic hq ha,
    restartFourDeltaScalar_zero_eq_quotientArithmetic hq] at hzero hone
  rw [restartFourDirectNumeratorValue_one_eq_plusArithmetic hq ha,
    restartFourDeltaScalar_one_eq_quotientArithmetic hq] at hone
  rw [restartFourVH_eq_affine]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  dsimp [restartFourEndpointNumeratorLinearArithmetic,
    restartFourEndpointLinearArithmetic]
  rw [hone, hzero]
  ring

lemma restartFourTangentBracketReduced_eq_tangentNumerator_eval_external
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (h g : Fin 2) :
    restartFourTangentBracketReducedArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) =
      (restartFourTangentNumerator restartFourRootSkeleton q a g).eval
          (restartFourExternalScalar q h) +
        2 * restartFourVCArithmetic (restartFourExternalScalar q g) := by
  have hlinear :=
    restartFourEndpointNumeratorLinearArithmetic_eq_VH_eval hq ha g
      (restartFourExternalScalar q h)
  have hfac := restartFourTangentNumerator_eq_Delta_mul_VH
    (alpha := fun _ ↦ 0) (amplitude := fun _ _ ↦ 0)
    (tangent := fun _ _ _ _ ↦ 0) (qStar := 0) (omegaStar := 0)
    hq ha (restartFourP_eval_ne_zero_on_alpha ha)
      (restartFourQ_eval_ne_zero_on_parameter_alpha hq ha) g
  change restartFourTangentNumerator restartFourRootSkeleton q a g =
      restartFourDelta restartFourRootSkeleton q *
        restartFourVH restartFourRootSkeleton q a g at hfac
  have heval := congrArg
    (fun p : Polynomial ℝ ↦ p.eval (restartFourExternalScalar q h)) hfac
  simp only [eval_mul] at heval
  rw [restartFourTangentBracketReducedArithmetic, hlinear,
    ← restartFourDeltaScalar_external_eq_plusArithmetic hq h,
    restartFourDeltaScalar_eq_eval, ← heval]

lemma restartFourExternalScalar_ne_of_ne
    {q : ℝ} (hq : q ∈ restartFourQInterval) {g h : Fin 2}
    (hgh : g ≠ h) :
    restartFourExternalScalar q g ≠ restartFourExternalScalar q h := by
  have hzero := restartFourCritical_externalZero_mem hq
  have hone := restartFourCritical_externalOne_mem hq
  fin_cases g <;> fin_cases h
  · exact False.elim (hgh rfl)
  · norm_num at hzero hone ⊢
    linarith
  · norm_num at hzero hone ⊢
    linarith
  · exact False.elim (hgh rfl)

lemma restartFourPReducedKernelOffDiagonalSynthetic_eq_eval
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) {g h : Fin 2}
    (hgh : g ≠ h) :
    restartFourPReducedKernelOffDiagonalSyntheticArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) =
      (restartFourKP restartFourRootSkeleton q a g).eval
        (restartFourExternalScalar q h) := by
  have hk := restartFourReducedKernelP_eq_eval hq ha g
    (restartFourExternalScalar_ne_alpha hq ha h)
    (restartFourExternalScalar_ne_of_ne hq hgh)
  simpa only [restartFourPReducedKernelOffDiagonalSyntheticArithmetic,
    restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha,
    restartFourDeltaScalar_alpha_eq_quotientArithmetic hq ha,
    ← restartFourDeltaScalar_external_eq_plusArithmetic hq g,
    ← restartFourDeltaScalar_external_eq_plusArithmetic hq h,
    ← restartFourPScalar_eq_arithmetic] using hk

lemma restartFourQScalar_external_eq_negC_div_P
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    restartFourQScalar q (restartFourExternalScalar q g) =
      -restartFourC /
        restartFourPArithmeticValue (restartFourExternalScalar q g) := by
  rw [restartFourQScalar_eq_arithmetic]
  apply (eq_div_iff (restartFourPArithmetic_external_ne_zero hq g)).2
  rw [mul_comm]
  exact restartFourExternal_product_arithmetic hq g

lemma restartFourQReducedKernelOffDiagonalSynthetic_eq_eval
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) {g h : Fin 2}
    (hgh : g ≠ h) :
    restartFourQReducedKernelOffDiagonalSyntheticArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) =
      (restartFourKQ restartFourRootSkeleton q a g).eval
        (restartFourExternalScalar q h) := by
  have hk := restartFourReducedKernelQ_eq_eval hq ha g
    (restartFourExternalScalar_ne_alpha hq ha h)
    (restartFourExternalScalar_ne_of_ne hq hgh)
  simpa only [restartFourQReducedKernelOffDiagonalSyntheticArithmetic,
    restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha,
    restartFourDeltaScalar_alpha_eq_quotientArithmetic hq ha,
    ← restartFourDeltaScalar_external_eq_plusArithmetic hq g,
    ← restartFourDeltaScalar_external_eq_plusArithmetic hq h,
    ← restartFourQScalar_eq_arithmetic,
    restartFourQScalar_external_eq_negC_div_P hq] using hk

lemma tendsto_restartFourReducedKernel_diagonal
    {b r : ℝ → ℝ} {x db dr : ℝ}
    (hb : HasDerivAt b db x) (hr : HasDerivAt r dr x) :
    Tendsto
      (fun z ↦
        (b z * r x - b x * r z) / (x - z) -
          r z * r x / restartFourC)
      (𝓝[≠] x)
      (𝓝 (b x * dr - db * r x - r x ^ 2 / restartFourC)) := by
  let f : ℝ → ℝ := fun z ↦ b z * r x - b x * r z
  have hf : HasDerivAt f (db * r x - b x * dr) x := by
    exact (hb.mul_const (r x)).sub (hr.const_mul (b x))
  have hf0 : f x = 0 := by simp [f]
  have heq :
      (fun z ↦ f z / (x - z)) =ᶠ[𝓝[≠] x]
        (fun z ↦ -slope f x z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    rw [slope_def_field, hf0]
    field_simp [sub_ne_zero.mpr hz]
    ring
  have hfirst : Tendsto (fun z ↦ f z / (x - z)) (𝓝[≠] x)
      (𝓝 (-(db * r x - b x * dr))) := by
    exact hf.tendsto_slope.neg.congr' heq.symm
  have hrT : Tendsto r (𝓝[≠] x) (𝓝 (r x)) :=
    hr.continuousAt.tendsto.mono_left inf_le_left
  have hsecond : Tendsto (fun z ↦ r z * r x / restartFourC)
      (𝓝[≠] x) (𝓝 (r x * r x / restartFourC)) :=
    (hrT.mul tendsto_const_nhds).div_const restartFourC
  have hsub := hfirst.sub hsecond
  convert hsub using 1 <;> ring

lemma restartFourPReducedKernelDiagonalSynthetic_eq_eval
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourPReducedKernelDiagonalSyntheticArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) =
      (restartFourKP restartFourRootSkeleton q a g).eval
        (restartFourExternalScalar q g) := by
  let x := restartFourExternalScalar q g
  let b : ℝ → ℝ := fun z ↦ restartFourReducedBase
    (restartFourDeltaScalar q a) (restartFourPScalar a)
    (restartFourDeltaScalar q z) (restartFourPScalar z) a z
  let r : ℝ → ℝ := restartFourPScalar
  let db := restartFourReducedBaseZDerivArithmetic
    (restartFourDeltaScalar q a) (restartFourPScalar a)
    (restartFourPArithmeticDeriv a)
    (restartFourDeltaScalar q x)
    (restartFourDeltaSyntheticZDerivArithmetic q
      (restartFourMinusRootBranch q 2)
      (restartFourMinusRootBranch q 5) x)
    (restartFourPScalar x) (restartFourPArithmeticDeriv x) a x
  have hb : HasDerivAt b db x := by
    simpa [b, db, x] using restartFourPReducedBase_hasDerivAt hq ha g
  have hr : HasDerivAt r (restartFourPArithmeticDeriv x) x := by
    refine (restartFourPArithmeticValue_hasDerivAt x).congr_of_eventuallyEq ?_
    filter_upwards [] with z
    exact restartFourPScalar_eq_arithmetic z
  have hlim := tendsto_restartFourReducedKernel_diagonal hb hr
  have hxane : x ≠ a := by
    simpa [x] using restartFourExternalScalar_ne_alpha hq ha g
  have hza : ∀ᶠ z in 𝓝[≠] x, z ≠ a :=
    (eventually_ne_nhds hxane).filter_mono inf_le_left
  have heq :
      (fun z ↦
        (b z * r x - b x * r z) / (x - z) -
          r z * r x / restartFourC) =ᶠ[𝓝[≠] x]
        (fun z ↦ (restartFourKP restartFourRootSkeleton q a g).eval z) := by
    filter_upwards [hza, self_mem_nhdsWithin] with z hza' hzx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hzx
    simpa [b, r, x, restartFourReducedKernel] using
      restartFourReducedKernelP_eq_eval hq ha g hza' (Ne.symm hzx)
  have hkT : Tendsto
      (fun z ↦ (restartFourKP restartFourRootSkeleton q a g).eval z)
      (𝓝[≠] x)
      (𝓝 ((restartFourKP restartFourRootSkeleton q a g).eval x)) :=
    (restartFourKP restartFourRootSkeleton q a g).continuousAt.tendsto.mono_left
      inf_le_left
  have hdiag :
      b x * restartFourPArithmeticDeriv x - db * r x -
          r x ^ 2 / restartFourC =
        (restartFourKP restartFourRootSkeleton q a g).eval x :=
    tendsto_nhds_unique (hlim.congr' heq) hkT
  simpa only [restartFourPReducedKernelDiagonalSyntheticArithmetic,
    restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha,
    restartFourDeltaScalar_alpha_eq_quotientArithmetic hq ha,
    ← restartFourDeltaScalar_external_eq_plusArithmetic hq g,
    ← restartFourPScalar_eq_arithmetic, b, r, db, x] using hdiag

lemma restartFourQReducedKernelDiagonalSynthetic_eq_eval
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourQReducedKernelDiagonalSyntheticArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) =
      (restartFourKQ restartFourRootSkeleton q a g).eval
        (restartFourExternalScalar q g) := by
  let x := restartFourExternalScalar q g
  let b : ℝ → ℝ := fun z ↦ restartFourReducedBase
    (restartFourDeltaScalar q a) (restartFourQScalar q a)
    (restartFourDeltaScalar q z) (restartFourQScalar q z) a z
  let r : ℝ → ℝ := restartFourQScalar q
  let db := restartFourReducedBaseZDerivArithmetic
    (restartFourDeltaScalar q a) (restartFourQScalar q a)
    (restartFourQArithmeticDeriv q a)
    (restartFourDeltaScalar q x)
    (restartFourDeltaSyntheticZDerivArithmetic q
      (restartFourMinusRootBranch q 2)
      (restartFourMinusRootBranch q 5) x)
    (restartFourQScalar q x) (restartFourQArithmeticDeriv q x) a x
  have hb : HasDerivAt b db x := by
    simpa [b, db, x] using restartFourQReducedBase_hasDerivAt hq ha g
  have hr : HasDerivAt r (restartFourQArithmeticDeriv q x) x := by
    refine (restartFourQArithmeticValue_hasDerivAt q x).congr_of_eventuallyEq ?_
    filter_upwards [] with z
    exact restartFourQScalar_eq_arithmetic q z
  have hlim := tendsto_restartFourReducedKernel_diagonal hb hr
  have hxane : x ≠ a := by
    simpa [x] using restartFourExternalScalar_ne_alpha hq ha g
  have hza : ∀ᶠ z in 𝓝[≠] x, z ≠ a :=
    (eventually_ne_nhds hxane).filter_mono inf_le_left
  have heq :
      (fun z ↦
        (b z * r x - b x * r z) / (x - z) -
          r z * r x / restartFourC) =ᶠ[𝓝[≠] x]
        (fun z ↦ (restartFourKQ restartFourRootSkeleton q a g).eval z) := by
    filter_upwards [hza, self_mem_nhdsWithin] with z hza' hzx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hzx
    simpa [b, r, x, restartFourReducedKernel] using
      restartFourReducedKernelQ_eq_eval hq ha g hza' (Ne.symm hzx)
  have hkT : Tendsto
      (fun z ↦ (restartFourKQ restartFourRootSkeleton q a g).eval z)
      (𝓝[≠] x)
      (𝓝 ((restartFourKQ restartFourRootSkeleton q a g).eval x)) :=
    (restartFourKQ restartFourRootSkeleton q a g).continuousAt.tendsto.mono_left
      inf_le_left
  have hdiag :
      b x * restartFourQArithmeticDeriv q x - db * r x -
          r x ^ 2 / restartFourC =
        (restartFourKQ restartFourRootSkeleton q a g).eval x :=
    tendsto_nhds_unique (hlim.congr' heq) hkT
  simpa only [restartFourQReducedKernelDiagonalSyntheticArithmetic,
    restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha,
    restartFourDeltaScalar_alpha_eq_quotientArithmetic hq ha,
    ← restartFourDeltaScalar_external_eq_plusArithmetic hq g,
    ← restartFourQScalar_eq_arithmetic,
    restartFourQScalar_external_eq_negC_div_P hq, b, r, db, x] using hdiag

lemma restartFourTangentNumerator_eval_external_eq
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (h g : Fin 2) :
    (restartFourTangentNumerator restartFourRootSkeleton q a g).eval
        (restartFourExternalScalar q h) =
      (-4 * restartFourPArithmeticValue (restartFourExternalScalar q g) *
          (restartFourKP restartFourRootSkeleton q a g).eval
            (restartFourExternalScalar q h)) *
          restartFourQArithmeticValue q (restartFourExternalScalar q h) +
        restartFourPArithmeticValue (restartFourExternalScalar q h) *
          (4 * restartFourPArithmeticValue (restartFourExternalScalar q g) *
            (restartFourKQ restartFourRootSkeleton q a g).eval
              (restartFourExternalScalar q h)) -
        restartFourVCArithmetic (restartFourExternalScalar q g) -
        restartFourDirectNormalPlusArithmetic q a
            (restartFourExternalScalar q g) *
          ((restartFourDeltaPlusArithmetic
                (restartFourMinusRootBranch q 2)
                (restartFourMinusRootBranch q 5)
                (restartFourExternalScalar q h) -
              restartFourDeltaQuotientArithmetic q
                (restartFourMinusRootBranch q 2)
                (restartFourMinusRootBranch q 5) a) /
            (restartFourExternalScalar q h - a)) := by
  have hya := restartFourExternalScalar_ne_alpha hq ha h
  simp only [restartFourTangentNumerator, restartFourPG, restartFourQG,
    eval_add, eval_sub, eval_mul, eval_C]
  rw [restartFourLPolynomial_eval_eq _ _ _ hya,
    ← restartFourExternalScalar_eq_root,
    ← restartFourPScalar_eq_eval (restartFourExternalScalar q g),
    ← restartFourPScalar_eq_eval (restartFourExternalScalar q h),
    ← restartFourQScalar_eq_eval q (restartFourExternalScalar q h),
    restartFourPScalar_eq_arithmetic,
    restartFourPScalar_eq_arithmetic,
    restartFourQScalar_eq_arithmetic,
    ← restartFourDirectVC_eq, restartFourDirectVC_eq_arithmetic,
    ← restartFourDirectNormal_eq, restartFourDirectNormal_eq_plusArithmetic hq ha,
    ← restartFourDeltaScalar_eq_eval q (restartFourExternalScalar q h),
    ← restartFourDeltaScalar_eq_eval q a,
    restartFourDeltaScalar_external_eq_plusArithmetic hq,
    restartFourDeltaScalar_alpha_eq_quotientArithmetic hq ha]

theorem restartFourTangentBracketDiagonalSynthetic_eq_reduced
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourTangentBracketDiagonalSyntheticArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) =
      restartFourTangentBracketReducedArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q g) := by
  rw [restartFourTangentBracketReduced_eq_tangentNumerator_eval_external
    hq ha g g]
  rw [restartFourTangentNumerator_eval_external_eq hq ha g g]
  rw [← restartFourPReducedKernelDiagonalSynthetic_eq_eval hq ha g,
    ← restartFourQReducedKernelDiagonalSynthetic_eq_eval hq ha g]
  have hqval :
      restartFourQArithmeticValue q (restartFourExternalScalar q g) =
        -restartFourC /
          restartFourPArithmeticValue (restartFourExternalScalar q g) := by
    rw [← restartFourQScalar_eq_arithmetic]
    exact restartFourQScalar_external_eq_negC_div_P hq g
  rw [hqval]
  simp only [restartFourTangentBracketDiagonalSyntheticArithmetic]
  rw [restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha]
  have hp := restartFourPArithmetic_external_ne_zero hq g
  field_simp [hp]
  ring

theorem restartFourTangentBracketOffDiagonalSynthetic_eq_reduced
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) {g h : Fin 2}
    (hgh : g ≠ h) :
    restartFourTangentBracketOffDiagonalSyntheticArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) =
      restartFourTangentBracketReducedArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) := by
  rw [restartFourTangentBracketReduced_eq_tangentNumerator_eval_external
    hq ha h g]
  rw [restartFourTangentNumerator_eval_external_eq hq ha h g]
  rw [← restartFourPReducedKernelOffDiagonalSynthetic_eq_eval hq ha hgh,
    ← restartFourQReducedKernelOffDiagonalSynthetic_eq_eval hq ha hgh]
  have hqval :
      restartFourQArithmeticValue q (restartFourExternalScalar q h) =
        -restartFourC /
          restartFourPArithmeticValue (restartFourExternalScalar q h) := by
    rw [← restartFourQScalar_eq_arithmetic]
    exact restartFourQScalar_external_eq_negC_div_P hq h
  rw [hqval]
  simp only [restartFourTangentBracketOffDiagonalSyntheticArithmetic]
  rw [restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha]
  have hp := restartFourPArithmetic_external_ne_zero hq h
  field_simp [hp]
  ring

theorem restartFourTangentBracket00_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentBracketReducedArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 0) ∈
      Icc (31788 : ℝ) (31790 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  have hh0 : h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ) := by
    simpa [h0] using restartFourCritical_removedZero_mem hq
  have hh1 : h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ) := by
    simpa [h1] using restartFourCritical_removedOne_mem hq
  have hx0 : x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ) := by
    simpa [x0] using restartFourCritical_externalZero_mem hq
  have hkp := restartFourPDiagonalKernel0_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0
  have hkq := restartFourQDiagonalKernel0_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0
  have hcell := restartFourTangentBracket00_fromCells_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 _ hkp _ hkq
  rw [← restartFourTangentBracketDiagonalSynthetic_eq_fromCells] at hcell
  rw [restartFourTangentBracketDiagonalSynthetic_eq_reduced hq ha 0] at hcell
  simpa [a, h0, h1, x0] using hcell

theorem restartFourTangentBracket11_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentBracketReducedArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 1)
        (restartFourExternalScalar q 1) ∈
      Icc (3 : ℝ) (4 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x1 := restartFourExternalScalar q 1
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  have hh0 : h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ) := by
    simpa [h0] using restartFourCritical_removedZero_mem hq
  have hh1 : h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ) := by
    simpa [h1] using restartFourCritical_removedOne_mem hq
  have hx1 : x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ) := by
    simpa [x1] using restartFourCritical_externalOne_mem hq
  have hkp := restartFourPDiagonalKernel1_raw
    q hq' a ha' h0 hh0 h1 hh1 x1 hx1
  have hkq := restartFourQDiagonalKernel1_raw
    q hq' a ha' h0 hh0 h1 hh1 x1 hx1
  have hcell := restartFourTangentBracket11_fromCells_raw
    q hq' a ha' h0 hh0 h1 hh1 x1 hx1 _ hkp _ hkq
  rw [← restartFourTangentBracketDiagonalSynthetic_eq_fromCells] at hcell
  rw [restartFourTangentBracketDiagonalSynthetic_eq_reduced hq ha 1] at hcell
  simpa [a, h0, h1, x1] using hcell

lemma restartFourReducedKernel_swap
    {da ra dx rx dz rz a x z : ℝ} (hxz : x ≠ z) :
    restartFourReducedKernel da ra dx rx dz rz a x z =
      restartFourReducedKernel da ra dz rz dx rx a z x := by
  unfold restartFourReducedKernel
  field_simp [sub_ne_zero.mpr hxz, sub_ne_zero.mpr (Ne.symm hxz)]
  ring

lemma restartFourPReducedKernelOffDiagonalSynthetic_swap
    {q a h0 h1 x z : ℝ} (hxz : x ≠ z) :
    restartFourPReducedKernelOffDiagonalSyntheticArithmetic
        q a h0 h1 x z =
      restartFourPReducedKernelOffDiagonalSyntheticArithmetic
        q a h0 h1 z x := by
  unfold restartFourPReducedKernelOffDiagonalSyntheticArithmetic
  exact restartFourReducedKernel_swap hxz

lemma restartFourQReducedKernelOffDiagonalSynthetic_swap
    {q a h0 h1 x z : ℝ} (hxz : x ≠ z) :
    restartFourQReducedKernelOffDiagonalSyntheticArithmetic
        q a h0 h1 x z =
      restartFourQReducedKernelOffDiagonalSyntheticArithmetic
        q a h0 h1 z x := by
  unfold restartFourQReducedKernelOffDiagonalSyntheticArithmetic
  exact restartFourReducedKernel_swap hxz

theorem restartFourTangentBracket01_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentBracketReducedArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 1)
        (restartFourExternalScalar q 0) ∈
      Icc (-5 : ℝ) (-4 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  let x1 := restartFourExternalScalar q 1
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  have hh0 : h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ) := by
    simpa [h0] using restartFourCritical_removedZero_mem hq
  have hh1 : h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ) := by
    simpa [h1] using restartFourCritical_removedOne_mem hq
  have hx0 : x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ) := by
    simpa [x0] using restartFourCritical_externalZero_mem hq
  have hx1 : x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ) := by
    simpa [x1] using restartFourCritical_externalOne_mem hq
  have hkpRaw := restartFourPOffDiagonalKernel01_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkqRaw := restartFourQOffDiagonalKernel01_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hxne : x1 ≠ x0 := by
    simpa [x0, x1] using restartFourExternalScalar_ne_of_ne hq
      (by decide : (1 : Fin 2) ≠ 0)
  have hkp : restartFourPReducedKernelOffDiagonalSyntheticArithmetic
      q a h0 h1 x1 x0 ∈
        Icc (460469 / 100000 : ℝ) (460470 / 100000 : ℝ) := by
    rw [restartFourPReducedKernelOffDiagonalSynthetic_swap hxne]
    exact hkpRaw
  have hkq : restartFourQReducedKernelOffDiagonalSyntheticArithmetic
      q a h0 h1 x1 x0 ∈
        Icc (605432 / 100000 : ℝ) (605434 / 100000 : ℝ) := by
    rw [restartFourQReducedKernelOffDiagonalSynthetic_swap hxne]
    exact hkqRaw
  have hcell := restartFourTangentBracket01_fromCells_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 x1 hx1 _ hkp _ hkq
  rw [← restartFourTangentBracketOffDiagonalSynthetic_eq_fromCells] at hcell
  rw [restartFourTangentBracketOffDiagonalSynthetic_eq_reduced hq ha
    (by decide : (1 : Fin 2) ≠ 0)] at hcell
  simpa [a, h0, h1, x0, x1] using hcell

theorem restartFourTangentBracket10_certified
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourTangentBracketReducedArithmetic q
        (restartFourCriticalAlpha hb q)
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q 0)
        (restartFourExternalScalar q 1) ∈
      Icc (-38470 : ℝ) (-38465 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  let x1 := restartFourExternalScalar q 1
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha : a ∈ restartFourAlphaInterval := by
    simpa [a] using (restartFourCriticalAlpha_spec hb hq).1
  have ha' : a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ) := by
    simpa [restartFourAlphaInterval] using ha
  have hh0 : h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ) := by
    simpa [h0] using restartFourCritical_removedZero_mem hq
  have hh1 : h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ) := by
    simpa [h1] using restartFourCritical_removedOne_mem hq
  have hx0 : x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ) := by
    simpa [x0] using restartFourCritical_externalZero_mem hq
  have hx1 : x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ) := by
    simpa [x1] using restartFourCritical_externalOne_mem hq
  have hkp := restartFourPOffDiagonalKernel01_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hkq := restartFourQOffDiagonalKernel01_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 x1 hx1
  have hcell := restartFourTangentBracket10_fromCells_raw
    q hq' a ha' h0 hh0 h1 hh1 x0 hx0 x1 hx1 _ hkp _ hkq
  rw [← restartFourTangentBracketOffDiagonalSynthetic_eq_fromCells] at hcell
  rw [restartFourTangentBracketOffDiagonalSynthetic_eq_reduced hq ha
    (by decide : (0 : Fin 2) ≠ 1)] at hcell
  simpa [a, h0, h1, x0, x1] using hcell

end

end ProofProject
