module

public import ProofProject.SixNodeOneFaceEndpointAllocationPath
public import ProofProject.SixNodeOneFaceEndpointTransverseProductCoprime
public import ProofProject.SixNodePositiveQuadraticGcdSplit

@[expose] public section


/-!
# One-face allocation through a quadratic-gcd collision

The same-allocation split breaks both common roots.  A moving constant term
in the recovered quadratic normalizes the deleted weight to the allocation
parameter; sampling that parameter at `q²` gives the signed one-face path.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 7000000

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

def oneFaceQuadraticGcdEndpointDenominator
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (alpha : Fin 6) (t : ℝ) : ℝ :=
  sixNodeNodalWeight lam alpha *
    (sixNodeQuadraticGcdSameRight (d.root t)).eval (lam alpha)

def oneFaceQuadraticGcdEndpointQuadraticParam
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (t : ℝ) : Polynomial ℝ :=
  sixNodeExplicitRecoveredQuadratic lam base +
    C (t / d.oneFaceQuadraticGcdEndpointDenominator lam alpha t)

def oneFaceQuadraticGcdEndpointWeightCurve
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (q : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.oneFaceQuadraticGcdEndpointQuadraticParam
      lam base alpha (q ^ 2))
    (sixNodeQuadraticGcdSameRight (d.root (q ^ 2)))

def oneFaceQuadraticGcdEndpointWeightSwapCurve
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (q : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.oneFaceQuadraticGcdEndpointQuadraticParam
      lam base alpha (q ^ 2))
    (sixNodeQuadraticGcdSameLeft (d.root (q ^ 2)))

theorem oneFaceQuadraticGcdEndpointDenominator_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (alpha : Fin 6) :
    AnalyticAt ℝ (d.oneFaceQuadraticGcdEndpointDenominator lam alpha) 0 := by
  exact analyticAt_const.mul (d.sameRight_eval_analyticAt (lam alpha))

theorem oneFaceQuadraticGcdEndpointDenominator_zero_ne
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceQuadraticGcdEndpointDenominator lam alpha 0 ≠ 0 := by
  unfold oneFaceQuadraticGcdEndpointDenominator
  rw [hQzero]
  exact sixNodeOneFaceEndpointFixedDenominator_ne_zero
    (alpha := alpha) hlam henergy hfixed

theorem oneFaceQuadraticGcdEndpointQuadraticParam_eval_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceQuadraticGcdEndpointDenominator lam alpha 0 ≠ 0)
    (x : ℝ) :
    AnalyticAt ℝ (fun t ↦
      (d.oneFaceQuadraticGcdEndpointQuadraticParam
        lam base alpha t).eval x) 0 := by
  unfold oneFaceQuadraticGcdEndpointQuadraticParam
  simp only [eval_add, eval_C]
  exact analyticAt_const.add
    (analyticAt_id.div
      (d.oneFaceQuadraticGcdEndpointDenominator_analyticAt lam alpha) hden)

theorem oneFaceQuadraticGcdEndpointQuadraticParam_isMonicOfDegree
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hK : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2)
    (t : ℝ) :
    (d.oneFaceQuadraticGcdEndpointQuadraticParam
      lam base alpha t).IsMonicOfDegree 2 := by
  apply hK.add_right
  simp

theorem oneFaceQuadraticGcdEndpointWeightCurve_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceQuadraticGcdEndpointDenominator lam alpha 0 ≠ 0) :
    AnalyticAt ℝ (d.oneFaceQuadraticGcdEndpointWeightCurve
      lam base alpha) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun q ↦
    sixNodeNodalWeight lam i *
      (d.oneFaceQuadraticGcdEndpointQuadraticParam
        lam base alpha (q ^ 2)).eval (lam i) *
      (sixNodeQuadraticGcdSameRight (d.root (q ^ 2))).eval (lam i)) 0
  exact (analyticAt_const.mul
      ((d.oneFaceQuadraticGcdEndpointQuadraticParam_eval_analyticAt
        lam base alpha hden (lam i)).comp_of_eq
          (analyticAt_id.pow 2) (by norm_num))).mul
    ((d.sameRight_eval_analyticAt (lam i)).comp_of_eq
      (analyticAt_id.pow 2) (by norm_num))

theorem oneFaceQuadraticGcdEndpointWeightSwapCurve_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceQuadraticGcdEndpointDenominator lam alpha 0 ≠ 0) :
    AnalyticAt ℝ (d.oneFaceQuadraticGcdEndpointWeightSwapCurve
      lam base alpha) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun q ↦
    sixNodeNodalWeight lam i *
      (d.oneFaceQuadraticGcdEndpointQuadraticParam
        lam base alpha (q ^ 2)).eval (lam i) *
      (sixNodeQuadraticGcdSameLeft (d.root (q ^ 2))).eval (lam i)) 0
  exact (analyticAt_const.mul
      ((d.oneFaceQuadraticGcdEndpointQuadraticParam_eval_analyticAt
        lam base alpha hden (lam i)).comp_of_eq
          (analyticAt_id.pow 2) (by norm_num))).mul
    ((d.sameLeft_eval_analyticAt (lam i)).comp_of_eq
      (analyticAt_id.pow 2) (by norm_num))

theorem oneFaceQuadraticGcdEndpointWeightCurve_zero
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha 0 = base := by
  unfold oneFaceQuadraticGcdEndpointWeightCurve
    oneFaceQuadraticGcdEndpointQuadraticParam
  norm_num only [zero_pow]
  rw [zero_div, C_0, add_zero, hQzero]
  exact sixNodeFixedFactorWeight_explicit_eq_of_regular
    hlam hdet henergy hfixed

theorem oneFaceQuadraticGcdEndpointWeightSwapCurve_zero
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceQuadraticGcdEndpointWeightSwapCurve lam base alpha 0 =
      threeStepWeightMap lam base := by
  have hKmono := sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
    hlam hdet henergy
  have hfixedZero : sixNodeQuadraticGcdSameLeft (d.root 0) *
        sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    rw [hPzero, hQzero]
    exact hfixed
  have hweightZero : sixNodeFixedFactorWeight lam
      (sixNodeExplicitRecoveredQuadratic lam base)
      (sixNodeQuadraticGcdSameRight (d.root 0)) = base := by
    rw [hQzero]
    exact sixNodeFixedFactorWeight_explicit_eq_of_regular
      hlam hdet henergy hfixed
  have hdetWeight : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam
        (sixNodeExplicitRecoveredQuadratic lam base)
        (sixNodeQuadraticGcdSameRight (d.root 0)))).det ≠ 0 := by
    rw [hweightZero]
    exact hdet
  have hmapRaw := threeStepWeightMap_fixedFactorWeight
    hlam (sixNodeQuadraticGcdSameLeft_isMonicOfDegree (d.root 0))
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root 0))
      hKmono henergy hfixedZero hdetWeight
  have hmap : threeStepWeightMap lam
        (d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha 0) =
      d.oneFaceQuadraticGcdEndpointWeightSwapCurve lam base alpha 0 := by
    simpa [oneFaceQuadraticGcdEndpointWeightCurve,
      oneFaceQuadraticGcdEndpointWeightSwapCurve,
      oneFaceQuadraticGcdEndpointQuadraticParam] using hmapRaw
  rw [d.oneFaceQuadraticGcdEndpointWeightCurve_zero
    hlam hdet henergy hfixed hQzero] at hmap
  exact hmap.symm

theorem sum_oneFaceQuadraticGcdEndpointWeightCurve_eq_one
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hK : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2)
    (q : ℝ) :
    ∑ i : Fin 6,
      d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha q i = 1 := by
  exact sum_sixNodeFixedFactorWeight_eq_one hlam
    (d.oneFaceQuadraticGcdEndpointQuadraticParam_isMonicOfDegree
      hK (q ^ 2))
    (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root (q ^ 2)))

theorem eventually_oneFaceQuadraticGcdEndpointWeightCurve_alpha
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hden : d.oneFaceQuadraticGcdEndpointDenominator lam alpha 0 ≠ 0) :
    ∀ᶠ q in nhds 0,
      d.oneFaceQuadraticGcdEndpointWeightCurve
        lam base alpha q alpha = q ^ 2 := by
  have hKalpha :
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam alpha) = 0 := by
    have hi := sixNode_explicit_recovery_identity_of_regular
      hlam hdet henergy alpha
    rw [hbaseAlpha, zero_mul] at hi
    have hcoeff : threeStepWeightEnergy lam base *
        sixNodeNodalWeight lam alpha ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam alpha)
    exact (mul_eq_zero.mp
      (by simpa [mul_assoc] using hi.symm)).resolve_left hcoeff
  have hdenEvent : ∀ᶠ t in nhds 0,
      d.oneFaceQuadraticGcdEndpointDenominator lam alpha t ≠ 0 :=
    (d.oneFaceQuadraticGcdEndpointDenominator_analyticAt lam alpha)
      |>.continuousAt.tendsto.eventually (eventually_ne_nhds hden)
  have hsqT : Tendsto (fun q : ℝ ↦ q ^ 2) (nhds 0) (nhds 0) := by
    convert (show ContinuousAt (fun q : ℝ ↦ q ^ 2) 0 by fun_prop).tendsto
      using 1 <;> norm_num
  filter_upwards [hsqT.eventually hdenEvent] with q hdenq
  unfold oneFaceQuadraticGcdEndpointWeightCurve
    oneFaceQuadraticGcdEndpointQuadraticParam sixNodeFixedFactorWeight
  simp only [eval_add, eval_C, hKalpha, zero_add]
  unfold oneFaceQuadraticGcdEndpointDenominator at hdenq ⊢
  have hcancel := mul_div_cancel_right₀ (q ^ 2) hdenq
  convert hcancel using 1 <;> ring

theorem oneFaceQuadraticGcdEndpointWeightCurve_hasDerivAt_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceQuadraticGcdEndpointDenominator lam alpha 0 ≠ 0) :
    HasDerivAt (d.oneFaceQuadraticGcdEndpointWeightCurve
      lam base alpha) 0 0 := by
  have hcurve := d.oneFaceQuadraticGcdEndpointWeightCurve_analyticAt
    lam base alpha hden
  apply hasDerivAt_pi.2
  intro i
  have hiA : AnalyticAt ℝ (fun q ↦
      d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha q i) 0 := by
    rw [analyticAt_pi_iff] at hcurve
    exact hcurve i
  have hiHas := hiA.differentiableAt.hasDerivAt
  have heven : (fun q : ℝ ↦
      d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha (-q) i)
      =ᶠ[nhds 0] (fun q ↦
        d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha q i) :=
    Filter.Eventually.of_forall fun q ↦ by
      simp [oneFaceQuadraticGcdEndpointWeightCurve]
  have hzero :=
    ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero hiHas heven
  simpa only [Pi.zero_apply] using hiHas.congr_deriv hzero

/-- Actual punctured data for the normalized one-face quadratic-gcd
allocation. -/
structure SixNodeOneFaceQuadraticGcdAllocationActualData
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (q : ℝ) : Prop where
  positive : ∀ i, 0 < d.oneFaceQuadraticGcdEndpointWeightCurve
    lam base alpha q i
  weight_sum : ∑ i : Fin 6,
    d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha q i = 1
  regular :
    (finiteMomentGram 3 lam
      (d.oneFaceQuadraticGcdEndpointWeightCurve
        lam base alpha q)).det ≠ 0 ∧
    threeStepWeightEnergy lam
      (d.oneFaceQuadraticGcdEndpointWeightCurve
        lam base alpha q) ≠ 0 ∧
    (finiteMomentGram 3 lam
      (threeStepWeightMap lam
        (d.oneFaceQuadraticGcdEndpointWeightCurve
          lam base alpha q))).det ≠ 0 ∧
    threeStepWeightEnergy lam
      (threeStepWeightMap lam
        (d.oneFaceQuadraticGcdEndpointWeightCurve
          lam base alpha q)) ≠ 0
  fixed_sheet :
    sixNodeCanonicalCubic lam
        (d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha q) *
      sixNodeCanonicalCubic lam
        (threeStepWeightMap lam
          (d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha q)) =
    sixNodeNodalPolynomial lam +
      C (threeStepWeightEnergy lam
        (d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha q))
  coprime : IsCoprime
    (sixNodeCanonicalCubic lam
      (d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha q))
    (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam
        (d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha q)))
  factor_normal_zero : sixNodeExplicitFactorNormal lam
    (d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha q) = 0

theorem eventually_oneFaceQuadraticGcdAllocationActualData
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ q in nhds 0, 0 < q →
      SixNodeOneFaceQuadraticGcdAllocationActualData
        d lam base alpha q := by
  let W := d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha
  let W₁ := d.oneFaceQuadraticGcdEndpointWeightSwapCurve lam base alpha
  have hKmono := sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
    hlam hdet henergy
  have hden := d.oneFaceQuadraticGcdEndpointDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have hWA : AnalyticAt ℝ W 0 := by
    simpa only [W] using
      d.oneFaceQuadraticGcdEndpointWeightCurve_analyticAt
        lam base alpha hden
  have hW₁A : AnalyticAt ℝ W₁ 0 := by
    simpa only [W₁] using
      d.oneFaceQuadraticGcdEndpointWeightSwapCurve_analyticAt
        lam base alpha hden
  have hWzero : W 0 = base := by
    simpa only [W] using d.oneFaceQuadraticGcdEndpointWeightCurve_zero
      hlam hdet henergy hfixed hQzero
  have hW₁zero : W₁ 0 = threeStepWeightMap lam base := by
    simpa only [W₁] using
      d.oneFaceQuadraticGcdEndpointWeightSwapCurve_zero
        hlam hdet henergy hfixed hPzero hQzero
  have hdetEvent : ∀ᶠ q in nhds 0,
      (finiteMomentGram 3 lam (W q)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous
      |>.continuousAt.tendsto.comp hWA.continuousAt.tendsto
    rw [hWzero] at ht
    simpa only [Function.comp_apply] using
      ht.eventually (eventually_ne_nhds hdet)
  have hdetSwapEvent : ∀ᶠ q in nhds 0,
      (finiteMomentGram 3 lam (W₁ q)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous
      |>.continuousAt.tendsto.comp hW₁A.continuousAt.tendsto
    rw [hW₁zero] at ht
    simpa only [Function.comp_apply] using
      ht.eventually (eventually_ne_nhds hdetNext)
  have hretainedEvent : ∀ᶠ q in nhds 0,
      ∀ i, i ≠ alpha → 0 < W q i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hia : i = alpha
    · exact Eventually.of_forall fun _ hi ↦ (hi hia).elim
    · have hi := (continuousAt_apply i (W 0)).tendsto.comp
        hWA.continuousAt.tendsto
      rw [hWzero] at hi
      exact (hi.eventually (eventually_gt_nhds
        (hbaseRetained i hia))).mono fun _ h _ ↦ h
  have halphaEvent :=
    d.eventually_oneFaceQuadraticGcdEndpointWeightCurve_alpha
      hlam hbaseAlpha hdet henergy hden
  have hCEvent : ∀ᶠ q in nhds 0,
      threeStepWeightEnergy lam base - (q ^ 2) ^ 2 ≠ 0 := by
    have hc : ContinuousAt (fun q : ℝ ↦
        threeStepWeightEnergy lam base - (q ^ 2) ^ 2) 0 := by fun_prop
    exact hc.tendsto.eventually (eventually_ne_nhds (by simpa using henergy))
  have hsqT : Tendsto (fun q : ℝ ↦ q ^ 2) (nhds 0) (nhds 0) := by
    convert (show ContinuousAt (fun q : ℝ ↦ q ^ 2) 0 by fun_prop).tendsto
      using 1 <;> norm_num
  have hfixedEvent : ∀ᶠ q in nhds 0,
      sixNodeQuadraticGcdSameLeft (d.root (q ^ 2)) *
          sixNodeQuadraticGcdSameRight (d.root (q ^ 2)) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base - (q ^ 2) ^ 2) := by
    exact (hsqT.eventually d.eventually_allocations_fixedProduct).mono
      fun _ h ↦ h.1
  have hcoprimeEvent : ∀ᶠ q in nhds 0, q ≠ 0 →
      IsCoprime (sixNodeQuadraticGcdSameLeft (d.root (q ^ 2)))
        (sixNodeQuadraticGcdSameRight (d.root (q ^ 2))) := by
    filter_upwards
      [hsqT.eventually d.eventually_allocations_coprime_of_ne] with q hq
    intro hq0
    exact (hq (pow_ne_zero 2 hq0)).1
  filter_upwards [hdetEvent, hdetSwapEvent, hretainedEvent, halphaEvent,
    hCEvent, hfixedEvent, hcoprimeEvent] with
    q hdetq hdetSwapq hretainedq halphaQ hCq hfixedq hcoprimeq
  intro hq
  let K := d.oneFaceQuadraticGcdEndpointQuadraticParam
    lam base alpha (q ^ 2)
  let P := sixNodeQuadraticGcdSameLeft (d.root (q ^ 2))
  let Q := sixNodeQuadraticGcdSameRight (d.root (q ^ 2))
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (sixNodeQuadraticGcdSameLeft_isMonicOfDegree (d.root (q ^ 2)))
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root (q ^ 2)))
      (d.oneFaceQuadraticGcdEndpointQuadraticParam_isMonicOfDegree
        hKmono (q ^ 2)) hCq hfixedq
      (by simpa only [W, oneFaceQuadraticGcdEndpointWeightCurve, K, Q]
        using hdetq)
      (by simpa only [W₁, oneFaceQuadraticGcdEndpointWeightSwapCurve, K, P]
        using hdetSwapq)
  rcases hactual with ⟨hmass, _hmassSwap, hcanonical,
    hcanonicalSwap, henergyW, henergySwap, hmap, _hrecover,
    _hrecoverSwap, hnormal⟩
  have hpositive : ∀ i, 0 < W q i := by
    intro i
    by_cases hia : i = alpha
    · subst i
      rw [show W q alpha = q ^ 2 by simpa only [W] using halphaQ]
      exact sq_pos_of_pos hq
    · exact hretainedq i hia
  have hfixedActual : sixNodeCanonicalCubic lam (W q) *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q)) =
      sixNodeNodalPolynomial lam +
        C (threeStepWeightEnergy lam (W q)) := by
    rw [show sixNodeCanonicalCubic lam (W q) = P by
          simpa only [W, oneFaceQuadraticGcdEndpointWeightCurve, P]
            using hcanonical,
      show threeStepWeightMap lam (W q) = W₁ q by
          simpa only [W, W₁, oneFaceQuadraticGcdEndpointWeightCurve,
            oneFaceQuadraticGcdEndpointWeightSwapCurve] using hmap,
      show sixNodeCanonicalCubic lam (W₁ q) = Q by
          simpa only [W₁, oneFaceQuadraticGcdEndpointWeightSwapCurve, Q]
            using hcanonicalSwap,
      show threeStepWeightEnergy lam (W q) =
          threeStepWeightEnergy lam base - (q ^ 2) ^ 2 by
          simpa only [W, oneFaceQuadraticGcdEndpointWeightCurve]
            using henergyW]
    exact hfixedq
  have hcoprimeActual : IsCoprime
      (sixNodeCanonicalCubic lam (W q))
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q))) := by
    rw [show sixNodeCanonicalCubic lam (W q) = P by
          simpa only [W, oneFaceQuadraticGcdEndpointWeightCurve, P]
            using hcanonical,
      show threeStepWeightMap lam (W q) = W₁ q by
          simpa only [W, W₁, oneFaceQuadraticGcdEndpointWeightCurve,
            oneFaceQuadraticGcdEndpointWeightSwapCurve] using hmap,
      show sixNodeCanonicalCubic lam (W₁ q) = Q by
          simpa only [W₁, oneFaceQuadraticGcdEndpointWeightSwapCurve, Q]
            using hcanonicalSwap]
    exact hcoprimeq hq.ne'
  refine {
    positive := by simpa only [W] using hpositive
    weight_sum := by simpa only [W, oneFaceQuadraticGcdEndpointWeightCurve]
      using hmass
    regular := ⟨by simpa only [W] using hdetq,
      by simpa only [W, oneFaceQuadraticGcdEndpointWeightCurve]
        using henergyW.trans_ne hCq, ?_, ?_⟩
    fixed_sheet := by simpa only [W] using hfixedActual
    coprime := by simpa only [W] using hcoprimeActual
    factor_normal_zero := by
      simpa only [W, oneFaceQuadraticGcdEndpointWeightCurve] using hnormal }
  · rw [show threeStepWeightMap lam (W q) = W₁ q by
        simpa only [W, W₁, oneFaceQuadraticGcdEndpointWeightCurve,
          oneFaceQuadraticGcdEndpointWeightSwapCurve] using hmap]
    exact hdetSwapq
  · rw [show threeStepWeightMap lam (W q) = W₁ q by
        simpa only [W, W₁, oneFaceQuadraticGcdEndpointWeightCurve,
          oneFaceQuadraticGcdEndpointWeightSwapCurve] using hmap]
    simpa only [W₁, oneFaceQuadraticGcdEndpointWeightSwapCurve] using
      henergySwap.trans_ne hCq

/-- The quadratic-gcd split supplies the exact punctured coprime endpoint
path consumed by the one-face coefficient theorem. -/
theorem exists_sixNodeOneFaceQuadraticGcdEndpointCoprimePath
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) :
    ∃ p : ℝ → SixNodeOneFaceWeightChartSpace alpha,
      p 0 = sixNodeOneFaceWeightChartOrigin alpha ∧
      HasDerivAt p (0, 1) 0 ∧
      (∀ q, (p q).2 = q) ∧
      ∀ᶠ q in nhds 0, 0 < q →
        SixNodeOneFaceEndpointCoprimePathPointData
          lam base alpha pivot (p q) := by
  let W := d.oneFaceQuadraticGcdEndpointWeightCurve lam base alpha
  have hKmono := sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
    hlam hdet henergy
  have hden := d.oneFaceQuadraticGcdEndpointDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have hWSum : ∀ q, ∑ i : Fin 6, W q i = 1 := by
    intro q
    simpa only [W] using
      d.sum_oneFaceQuadraticGcdEndpointWeightCurve_eq_one hlam hKmono q
  have hWzero : W 0 = base := by
    simpa only [W] using d.oneFaceQuadraticGcdEndpointWeightCurve_zero
      hlam hdet henergy hfixed hQzero
  have hWalpha : ∀ᶠ q in nhds 0, W q alpha = q ^ 2 := by
    simpa only [W] using
      d.eventually_oneFaceQuadraticGcdEndpointWeightCurve_alpha
        hlam hbaseAlpha hdet henergy hden
  have hWderiv : HasDerivAt W 0 0 := by
    simpa only [W] using
      d.oneFaceQuadraticGcdEndpointWeightCurve_hasDerivAt_zero
        lam base alpha hden
  obtain ⟨p, hpzero, hpderiv, hpsnd, hweight⟩ :=
    exists_sixNodeOneFaceSignedPath_of_weightCurve_eventually
      hbaseAlpha hap hsum W hWSum hWzero hWalpha hWderiv
  have hactual := d.eventually_oneFaceQuadraticGcdAllocationActualData
    hlam hbaseAlpha hbaseRetained hdet henergy hdetNext hfixed hPzero hQzero
  have hpcont : ContinuousAt p 0 := hpderiv.continuousAt
  have hpT : Tendsto p (nhds 0)
      (nhds (sixNodeOneFaceWeightChartOrigin alpha)) := by
    simpa only [hpzero] using hpcont.tendsto
  let lower : ℝ → ℝ := fun q ↦
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p q)
  let upper : ℝ → ℝ := fun q ↦
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p q)
  obtain ⟨hlowerA, hupperA⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs
  have hlowerCont : ContinuousAt lower 0 := by
    simpa only [lower, Function.comp_def] using
      hlowerA.continuousAt.comp_of_eq hpcont hpzero
  have hupperCont : ContinuousAt upper 0 := by
    simpa only [upper, Function.comp_def] using
      hupperA.continuousAt.comp_of_eq hpcont hpzero
  obtain ⟨hlowerZero, hupperZero⟩ :=
    sixNodeOneFace_currentRoots_origin_eq
      (alpha := alpha) (pivot := pivot) hK hrs
  have hlower0 : lower 0 = rho := by
    simpa only [lower, hpzero] using hlowerZero
  have hupper0 : upper 0 = sigma := by
    simpa only [upper, hpzero] using hupperZero
  have hrootOrder : ∀ᶠ q in nhds 0, lower q < upper q := by
    have hdiff : ContinuousAt (fun q ↦ upper q - lower q) 0 :=
      hupperCont.sub hlowerCont
    have hpos : 0 < upper 0 - lower 0 := by
      rw [hlower0, hupper0]
      exact sub_pos.mpr hrs
    exact (hdiff.tendsto.eventually (eventually_gt_nhds hpos)).mono
      fun _ h ↦ sub_pos.mp h
  refine ⟨p, hpzero, hpderiv, hpsnd, ?_⟩
  filter_upwards [hweight, hactual, hrootOrder] with
    q hweightq hactualq horder
  intro hq
  have data := hactualq hq
  have hfactor : sixNodeExplicitRecoveredQuadratic lam
        (sixNodeOneFaceWeight base alpha pivot (p q)) =
      (X - C (sixNodeOneFaceCurrentLowerRoot
        lam base alpha pivot (p q))) *
      (X - C (sixNodeOneFaceCurrentUpperRoot
        lam base alpha pivot (p q))) := by
    exact monicQuadratic_eq_factored_formula_roots
      (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam (by simpa only [hweightq] using data.regular.1)
          (by simpa only [hweightq] using data.regular.2.1)) horder
  refine {
    positive := by simpa only [hweightq] using data.positive
    weight_sum := by simpa only [hweightq] using data.weight_sum
    regular := by simpa only [hweightq] using data.regular
    roots_order := horder
    recovered_factor := hfactor
    fixed_sheet := by simpa only [hweightq] using data.fixed_sheet
    coprime := by simpa only [hweightq] using data.coprime
    factor_normal_zero := by
      simpa only [hweightq] using data.factor_normal_zero }

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
