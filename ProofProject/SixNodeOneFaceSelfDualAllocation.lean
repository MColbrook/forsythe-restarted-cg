module

public import ProofProject.SixNodeOneFaceEndpointAllocationPath
public import ProofProject.SixNodePositiveCubicGcdAllocationActual

@[expose] public section


/-!
# One-face allocation through a self-dual cubic collision

The cubic Morse split is sampled at the square of the signed face
amplitude.  A simultaneous constant displacement of the recovered
quadratic makes the deleted weight exactly that amplitude squared.  Thus
the curve has zero first weight jet, is positive on the punctured side, and
has coprime canonical cubics away from the self-dual collision.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 6000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Moving normalization denominator at the deleted node. -/
def oneFaceSelfDualEndpointDenominator
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam : Fin 6 → ℝ) (alpha : Fin 6) (t : ℝ) : ℝ :=
  sixNodeNodalWeight lam alpha * (d.diagonalRightCubic t).eval (lam alpha)

/-- Recovered quadratic displaced so that the deleted reconstructed weight
is the split parameter. -/
def oneFaceSelfDualEndpointQuadraticParam
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (t : ℝ) : Polynomial ℝ :=
  sixNodeExplicitRecoveredQuadratic lam base +
    C (t / d.oneFaceSelfDualEndpointDenominator lam alpha t)

/-- Reconstructed current weight before the signed square substitution. -/
def oneFaceSelfDualEndpointWeightParam
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (t : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.oneFaceSelfDualEndpointQuadraticParam lam base alpha t)
    (d.diagonalRightCubic t)

/-- Swapped reconstructed weight on the same moving quadratic. -/
def oneFaceSelfDualEndpointWeightSwapParam
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (t : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.oneFaceSelfDualEndpointQuadraticParam lam base alpha t)
    (d.diagonalLeftCubic t)

/-- Signed one-face self-dual curve. -/
def oneFaceSelfDualEndpointWeightCurve
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (q : ℝ) : Fin 6 → ℝ :=
  d.oneFaceSelfDualEndpointWeightParam lam base alpha (q ^ 2)

/-- Swapped signed one-face self-dual curve. -/
def oneFaceSelfDualEndpointWeightSwapCurve
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (q : ℝ) : Fin 6 → ℝ :=
  d.oneFaceSelfDualEndpointWeightSwapParam lam base alpha (q ^ 2)

theorem oneFaceSelfDualEndpointDenominator_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam : Fin 6 → ℝ) (alpha : Fin 6) :
    AnalyticAt ℝ (d.oneFaceSelfDualEndpointDenominator lam alpha) 0 := by
  exact analyticAt_const.mul (d.diagonalRightCubic_eval_analyticAt (lam alpha))

theorem oneFaceSelfDualEndpointDenominator_zero_ne
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hlam : Function.Injective lam)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : d.diagonalRightCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceSelfDualEndpointDenominator lam alpha 0 ≠ 0 := by
  unfold oneFaceSelfDualEndpointDenominator
  rw [hQzero]
  exact sixNodeOneFaceEndpointFixedDenominator_ne_zero
    (alpha := alpha) hlam henergy hfixed

theorem oneFaceSelfDualEndpointQuadraticParam_eval_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceSelfDualEndpointDenominator lam alpha 0 ≠ 0)
    (x : ℝ) :
    AnalyticAt ℝ (fun t ↦
      (d.oneFaceSelfDualEndpointQuadraticParam lam base alpha t).eval x) 0 := by
  unfold oneFaceSelfDualEndpointQuadraticParam
  simp only [eval_add, eval_C]
  exact analyticAt_const.add
    (analyticAt_id.div
      (d.oneFaceSelfDualEndpointDenominator_analyticAt lam alpha) hden)

theorem oneFaceSelfDualEndpointQuadraticParam_isMonicOfDegree
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hK : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2)
    (t : ℝ) :
    (d.oneFaceSelfDualEndpointQuadraticParam lam base alpha t).IsMonicOfDegree 2 := by
  apply hK.add_right
  simp

theorem oneFaceSelfDualEndpointWeightParam_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceSelfDualEndpointDenominator lam alpha 0 ≠ 0) :
    AnalyticAt ℝ (d.oneFaceSelfDualEndpointWeightParam lam base alpha) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun t ↦
    sixNodeNodalWeight lam i *
      (d.oneFaceSelfDualEndpointQuadraticParam lam base alpha t).eval (lam i) *
        (d.diagonalRightCubic t).eval (lam i)) 0
  exact (analyticAt_const.mul
    (d.oneFaceSelfDualEndpointQuadraticParam_eval_analyticAt
      lam base alpha hden (lam i))).mul
        (d.diagonalRightCubic_eval_analyticAt (lam i))

theorem oneFaceSelfDualEndpointWeightSwapParam_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceSelfDualEndpointDenominator lam alpha 0 ≠ 0) :
    AnalyticAt ℝ (d.oneFaceSelfDualEndpointWeightSwapParam lam base alpha) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun t ↦
    sixNodeNodalWeight lam i *
      (d.oneFaceSelfDualEndpointQuadraticParam lam base alpha t).eval (lam i) *
        (d.diagonalLeftCubic t).eval (lam i)) 0
  exact (analyticAt_const.mul
    (d.oneFaceSelfDualEndpointQuadraticParam_eval_analyticAt
      lam base alpha hden (lam i))).mul
        (d.diagonalLeftCubic_eval_analyticAt (lam i))

theorem oneFaceSelfDualEndpointWeightCurve_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceSelfDualEndpointDenominator lam alpha 0 ≠ 0) :
    AnalyticAt ℝ (d.oneFaceSelfDualEndpointWeightCurve lam base alpha) 0 := by
  exact (d.oneFaceSelfDualEndpointWeightParam_analyticAt
    lam base alpha hden).comp_of_eq (analyticAt_id.pow 2) (by norm_num)

theorem oneFaceSelfDualEndpointWeightSwapCurve_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceSelfDualEndpointDenominator lam alpha 0 ≠ 0) :
    AnalyticAt ℝ
      (d.oneFaceSelfDualEndpointWeightSwapCurve lam base alpha) 0 := by
  exact (d.oneFaceSelfDualEndpointWeightSwapParam_analyticAt
    lam base alpha hden).comp_of_eq (analyticAt_id.pow 2) (by norm_num)

theorem oneFaceSelfDualEndpointWeightCurve_hasDerivAt_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceSelfDualEndpointDenominator lam alpha 0 ≠ 0) :
    HasDerivAt (d.oneFaceSelfDualEndpointWeightCurve lam base alpha) 0 0 := by
  have hcurve := d.oneFaceSelfDualEndpointWeightCurve_analyticAt
    lam base alpha hden
  apply hasDerivAt_pi.2
  intro i
  have hiA : AnalyticAt ℝ
      (fun q ↦ d.oneFaceSelfDualEndpointWeightCurve lam base alpha q i) 0 := by
    rw [analyticAt_pi_iff] at hcurve
    exact hcurve i
  have hiHas := hiA.differentiableAt.hasDerivAt
  have heven : (fun q : ℝ ↦
      d.oneFaceSelfDualEndpointWeightCurve lam base alpha (-q) i) =ᶠ[nhds 0]
        (fun q ↦ d.oneFaceSelfDualEndpointWeightCurve lam base alpha q i) :=
    Filter.Eventually.of_forall fun q ↦ by
      simp [oneFaceSelfDualEndpointWeightCurve]
  have hzero :=
    ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero hiHas heven
  simpa only [Pi.zero_apply] using hiHas.congr_deriv hzero

theorem oneFaceSelfDualEndpointWeightCurve_zero
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : d.diagonalRightCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceSelfDualEndpointWeightCurve lam base alpha 0 = base := by
  unfold oneFaceSelfDualEndpointWeightCurve
    oneFaceSelfDualEndpointWeightParam
    oneFaceSelfDualEndpointQuadraticParam
  norm_num only [zero_pow]
  rw [zero_div, C_0, add_zero, hQzero]
  exact sixNodeFixedFactorWeight_explicit_eq_of_regular
    hlam hdet henergy hfixed

theorem oneFaceSelfDualEndpointWeightSwapCurve_zero
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.diagonalLeftCubic 0 = sixNodeCanonicalCubic lam base)
    (hQzero : d.diagonalRightCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceSelfDualEndpointWeightSwapCurve lam base alpha 0 =
      threeStepWeightMap lam base := by
  have hKmono :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hfixedZero : d.diagonalLeftCubic 0 * d.diagonalRightCubic 0 =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    rw [hPzero, hQzero]
    exact hfixed
  have hweightZero : sixNodeFixedFactorWeight lam
      (sixNodeExplicitRecoveredQuadratic lam base)
      (d.diagonalRightCubic 0) = base := by
    rw [hQzero]
    exact sixNodeFixedFactorWeight_explicit_eq_of_regular
      hlam hdet henergy hfixed
  have hdetWeight : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam
        (sixNodeExplicitRecoveredQuadratic lam base)
        (d.diagonalRightCubic 0))).det ≠ 0 := by
    rw [hweightZero]
    exact hdet
  have hmapRaw := threeStepWeightMap_fixedFactorWeight
    hlam (d.diagonalLeftCubic_isMonicOfDegree 0)
      (d.diagonalRightCubic_isMonicOfDegree 0)
      hKmono henergy hfixedZero hdetWeight
  have hmap : threeStepWeightMap lam
        (d.oneFaceSelfDualEndpointWeightCurve lam base alpha 0) =
      d.oneFaceSelfDualEndpointWeightSwapCurve lam base alpha 0 := by
    simpa [oneFaceSelfDualEndpointWeightCurve,
      oneFaceSelfDualEndpointWeightSwapCurve,
      oneFaceSelfDualEndpointWeightParam,
      oneFaceSelfDualEndpointWeightSwapParam,
      oneFaceSelfDualEndpointQuadraticParam] using hmapRaw
  rw [d.oneFaceSelfDualEndpointWeightCurve_zero
    hlam hdet henergy hfixed hQzero] at hmap
  exact hmap.symm

theorem eventually_oneFaceSelfDualEndpointWeightCurve_alpha
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hden : d.oneFaceSelfDualEndpointDenominator lam alpha 0 ≠ 0) :
    ∀ᶠ q in nhds 0,
      d.oneFaceSelfDualEndpointWeightCurve lam base alpha q alpha = q ^ 2 := by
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
      d.oneFaceSelfDualEndpointDenominator lam alpha t ≠ 0 :=
    (d.oneFaceSelfDualEndpointDenominator_analyticAt lam alpha).continuousAt.tendsto
      |>.eventually (eventually_ne_nhds hden)
  have hsqT : Tendsto (fun q : ℝ ↦ q ^ 2) (nhds 0) (nhds 0) := by
    have hsqC : ContinuousAt (fun q : ℝ ↦ q ^ 2) 0 :=
      continuousAt_id.pow 2
    convert hsqC.tendsto using 1 <;> norm_num
  filter_upwards [hsqT.eventually hdenEvent] with q hdenq
  unfold oneFaceSelfDualEndpointWeightCurve
    oneFaceSelfDualEndpointWeightParam
    oneFaceSelfDualEndpointQuadraticParam sixNodeFixedFactorWeight
  simp only [eval_add, eval_C, hKalpha, zero_add]
  unfold oneFaceSelfDualEndpointDenominator at hdenq ⊢
  have hcancel := mul_div_cancel_right₀ (q ^ 2) hdenq
  convert hcancel using 1 <;> ring

theorem sum_oneFaceSelfDualEndpointWeightCurve_eq_one
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hK : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2)
    (q : ℝ) :
    ∑ i : Fin 6, d.oneFaceSelfDualEndpointWeightCurve
      lam base alpha q i = 1 := by
  exact sum_sixNodeFixedFactorWeight_eq_one hlam
    (d.oneFaceSelfDualEndpointQuadraticParam_isMonicOfDegree hK (q ^ 2))
    (d.diagonalRightCubic_isMonicOfDegree (q ^ 2))

/-- Actual fixed-sheet information carried by the punctured one-face
self-dual allocation. -/
structure SixNodeOneFaceSelfDualAllocationActualData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (q : ℝ) : Prop where
  positive : ∀ i, 0 < d.oneFaceSelfDualEndpointWeightCurve lam base alpha q i
  weight_sum :
    ∑ i : Fin 6, d.oneFaceSelfDualEndpointWeightCurve lam base alpha q i = 1
  regular :
    (finiteMomentGram 3 lam
        (d.oneFaceSelfDualEndpointWeightCurve lam base alpha q)).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (d.oneFaceSelfDualEndpointWeightCurve lam base alpha q) ≠ 0 ∧
      (finiteMomentGram 3 lam
        (threeStepWeightMap lam
          (d.oneFaceSelfDualEndpointWeightCurve lam base alpha q))).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (threeStepWeightMap lam
          (d.oneFaceSelfDualEndpointWeightCurve lam base alpha q)) ≠ 0
  fixed_sheet :
    sixNodeCanonicalCubic lam
          (d.oneFaceSelfDualEndpointWeightCurve lam base alpha q) *
        sixNodeCanonicalCubic lam
          (threeStepWeightMap lam
            (d.oneFaceSelfDualEndpointWeightCurve lam base alpha q)) =
      sixNodeNodalPolynomial lam +
        C (threeStepWeightEnergy lam
          (d.oneFaceSelfDualEndpointWeightCurve lam base alpha q))
  coprime : IsCoprime
    (sixNodeCanonicalCubic lam
      (d.oneFaceSelfDualEndpointWeightCurve lam base alpha q))
    (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam
        (d.oneFaceSelfDualEndpointWeightCurve lam base alpha q)))
  factor_normal_zero :
    sixNodeExplicitFactorNormal lam
      (d.oneFaceSelfDualEndpointWeightCurve lam base alpha q) = 0

/-- Near a regular one-face self-dual collision, every positive signed
parameter gives an actual positive coprime fixed-sheet point. -/
theorem eventually_oneFaceSelfDualAllocationActualData
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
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
    (hPzero : d.diagonalLeftCubic 0 = sixNodeCanonicalCubic lam base)
    (hQzero : d.diagonalRightCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ q in nhds 0, 0 < q →
      SixNodeOneFaceSelfDualAllocationActualData d lam base alpha q := by
  let W : ℝ → Fin 6 → ℝ :=
    d.oneFaceSelfDualEndpointWeightCurve lam base alpha
  let W₁ : ℝ → Fin 6 → ℝ :=
    d.oneFaceSelfDualEndpointWeightSwapCurve lam base alpha
  have hKmono :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hden := d.oneFaceSelfDualEndpointDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have hWA : AnalyticAt ℝ W 0 := by
    simpa only [W] using
      d.oneFaceSelfDualEndpointWeightCurve_analyticAt lam base alpha hden
  have hW₁A : AnalyticAt ℝ W₁ 0 := by
    simpa only [W₁] using
      d.oneFaceSelfDualEndpointWeightSwapCurve_analyticAt lam base alpha hden
  have hWzero : W 0 = base := by
    simpa only [W] using
      d.oneFaceSelfDualEndpointWeightCurve_zero
        hlam hdet henergy hfixed hQzero
  have hW₁zero : W₁ 0 = threeStepWeightMap lam base := by
    simpa only [W₁] using
      d.oneFaceSelfDualEndpointWeightSwapCurve_zero
        hlam hdet henergy hfixed hPzero hQzero
  have hdetEvent : ∀ᶠ q in nhds 0,
      (finiteMomentGram 3 lam (W q)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hWA.continuousAt.tendsto
    rw [hWzero] at ht
    simpa only [Function.comp_apply] using
      ht.eventually (eventually_ne_nhds hdet)
  have hdetSwapEvent : ∀ᶠ q in nhds 0,
      (finiteMomentGram 3 lam (W₁ q)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hW₁A.continuousAt.tendsto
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
  have halphaEvent := d.eventually_oneFaceSelfDualEndpointWeightCurve_alpha
    hlam hbaseAlpha hdet henergy hden
  have hCEvent : ∀ᶠ q in nhds 0,
      threeStepWeightEnergy lam base - (q ^ 2) ^ 2 ≠ 0 := by
    have hc : ContinuousAt (fun q : ℝ ↦
        threeStepWeightEnergy lam base - (q ^ 2) ^ 2) 0 :=
      continuousAt_const.sub ((continuousAt_id.pow 2).pow 2)
    have hCzero :
        threeStepWeightEnergy lam base - ((0 : ℝ) ^ 2) ^ 2 ≠ 0 := by
      simpa using henergy
    exact hc.tendsto.eventually (eventually_ne_nhds hCzero)
  have hsqT : Tendsto (fun q : ℝ ↦ q ^ 2) (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (fun q : ℝ ↦ q ^ 2) 0 :=
      continuousAt_id.pow 2
    convert hc.tendsto using 1 <;> norm_num
  have hfixedEvent : ∀ᶠ q in nhds 0,
      d.diagonalLeftCubic (q ^ 2) * d.diagonalRightCubic (q ^ 2) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base - (q ^ 2) ^ 2) := by
    exact hsqT.eventually d.eventually_diagonalCubics_fixedProduct
  have hcoprimeEvent : ∀ᶠ q in nhds 0, q ≠ 0 →
      IsCoprime (d.diagonalLeftCubic (q ^ 2))
        (d.diagonalRightCubic (q ^ 2)) := by
    filter_upwards
      [hsqT.eventually d.eventually_diagonalCubics_coprime_of_ne] with q hq
    intro hq0
    exact hq (pow_ne_zero 2 hq0)
  filter_upwards [hdetEvent, hdetSwapEvent, hretainedEvent, halphaEvent,
    hCEvent, hfixedEvent, hcoprimeEvent] with
    q hdetq hdetSwapq hretainedq halphaQ hCq hfixedq hcoprimeq
  intro hq
  let K := d.oneFaceSelfDualEndpointQuadraticParam lam base alpha (q ^ 2)
  let P := d.diagonalLeftCubic (q ^ 2)
  let Q := d.diagonalRightCubic (q ^ 2)
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (d.diagonalLeftCubic_isMonicOfDegree (q ^ 2))
      (d.diagonalRightCubic_isMonicOfDegree (q ^ 2))
      (d.oneFaceSelfDualEndpointQuadraticParam_isMonicOfDegree
        hKmono (q ^ 2)) hCq hfixedq
      (by simpa only [W, oneFaceSelfDualEndpointWeightCurve,
          oneFaceSelfDualEndpointWeightParam, K, Q] using hdetq)
      (by simpa only [W₁, oneFaceSelfDualEndpointWeightSwapCurve,
          oneFaceSelfDualEndpointWeightSwapParam, K, P] using hdetSwapq)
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
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam (W q)) := by
    rw [show sixNodeCanonicalCubic lam (W q) = P by
          simpa only [W, oneFaceSelfDualEndpointWeightCurve,
            oneFaceSelfDualEndpointWeightParam, P] using hcanonical,
      show threeStepWeightMap lam (W q) = W₁ q by
          simpa only [W, W₁, oneFaceSelfDualEndpointWeightCurve,
            oneFaceSelfDualEndpointWeightSwapCurve,
            oneFaceSelfDualEndpointWeightParam,
            oneFaceSelfDualEndpointWeightSwapParam] using hmap,
      show sixNodeCanonicalCubic lam (W₁ q) = Q by
          simpa only [W₁, oneFaceSelfDualEndpointWeightSwapCurve,
            oneFaceSelfDualEndpointWeightSwapParam, Q] using hcanonicalSwap,
      show threeStepWeightEnergy lam (W q) =
          threeStepWeightEnergy lam base - (q ^ 2) ^ 2 by
          simpa only [W, oneFaceSelfDualEndpointWeightCurve,
            oneFaceSelfDualEndpointWeightParam] using henergyW]
    exact hfixedq
  have hcoprimeActual : IsCoprime
      (sixNodeCanonicalCubic lam (W q))
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q))) := by
    rw [show sixNodeCanonicalCubic lam (W q) = P by
          simpa only [W, oneFaceSelfDualEndpointWeightCurve,
            oneFaceSelfDualEndpointWeightParam, P] using hcanonical,
      show threeStepWeightMap lam (W q) = W₁ q by
          simpa only [W, W₁, oneFaceSelfDualEndpointWeightCurve,
            oneFaceSelfDualEndpointWeightSwapCurve,
            oneFaceSelfDualEndpointWeightParam,
            oneFaceSelfDualEndpointWeightSwapParam] using hmap,
      show sixNodeCanonicalCubic lam (W₁ q) = Q by
          simpa only [W₁, oneFaceSelfDualEndpointWeightSwapCurve,
            oneFaceSelfDualEndpointWeightSwapParam, Q] using hcanonicalSwap]
    exact hcoprimeq hq.ne'
  refine {
    positive := by simpa only [W] using hpositive
    weight_sum := by simpa only [W, oneFaceSelfDualEndpointWeightCurve,
      oneFaceSelfDualEndpointWeightParam] using hmass
    regular := ⟨by simpa only [W] using hdetq,
      by simpa only [W, oneFaceSelfDualEndpointWeightCurve,
          oneFaceSelfDualEndpointWeightParam] using henergyW.trans_ne hCq,
      ?_, ?_⟩
    fixed_sheet := by simpa only [W] using hfixedActual
    coprime := by simpa only [W] using hcoprimeActual
    factor_normal_zero := by simpa only [W,
      oneFaceSelfDualEndpointWeightCurve,
      oneFaceSelfDualEndpointWeightParam] using hnormal }
  · rw [show threeStepWeightMap lam (W q) = W₁ q by
        simpa only [W, W₁, oneFaceSelfDualEndpointWeightCurve,
          oneFaceSelfDualEndpointWeightSwapCurve,
          oneFaceSelfDualEndpointWeightParam,
          oneFaceSelfDualEndpointWeightSwapParam] using hmap]
    exact hdetSwapq
  · rw [show threeStepWeightMap lam (W q) = W₁ q by
        simpa only [W, W₁, oneFaceSelfDualEndpointWeightCurve,
          oneFaceSelfDualEndpointWeightSwapCurve,
          oneFaceSelfDualEndpointWeightParam,
          oneFaceSelfDualEndpointWeightSwapParam] using hmap]
    simpa only [W₁, oneFaceSelfDualEndpointWeightSwapCurve,
      oneFaceSelfDualEndpointWeightSwapParam] using henergySwap.trans_ne hCq

/-- The punctured one-face self-dual allocation supplies the exact signed
path required by the path endpoint theorem. -/
theorem exists_sixNodeOneFaceSelfDualEndpointCoprimePath
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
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
    (hPzero : d.diagonalLeftCubic 0 = sixNodeCanonicalCubic lam base)
    (hQzero : d.diagonalRightCubic 0 =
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
  let W : ℝ → Fin 6 → ℝ :=
    d.oneFaceSelfDualEndpointWeightCurve lam base alpha
  have hKmono :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hden := d.oneFaceSelfDualEndpointDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have hWSum : ∀ q, ∑ i : Fin 6, W q i = 1 := by
    intro q
    simpa only [W] using
      d.sum_oneFaceSelfDualEndpointWeightCurve_eq_one hlam hKmono q
  have hWzero : W 0 = base := by
    simpa only [W] using
      d.oneFaceSelfDualEndpointWeightCurve_zero
        hlam hdet henergy hfixed hQzero
  have hWalpha : ∀ᶠ q in nhds 0, W q alpha = q ^ 2 := by
    simpa only [W] using
      d.eventually_oneFaceSelfDualEndpointWeightCurve_alpha
        hlam hbaseAlpha hdet henergy hden
  have hWderiv : HasDerivAt W 0 0 := by
    simpa only [W] using
      d.oneFaceSelfDualEndpointWeightCurve_hasDerivAt_zero
        lam base alpha hden
  obtain ⟨p, hpzero, hpderiv, hpsnd, hweight⟩ :=
    exists_sixNodeOneFaceSignedPath_of_weightCurve_eventually
      hbaseAlpha hap hsum W hWSum hWzero hWalpha hWderiv
  have hactual := d.eventually_oneFaceSelfDualAllocationActualData
    hlam hbaseAlpha hbaseRetained hdet henergy hdetNext hfixed hPzero hQzero
  have hpcont : ContinuousAt p 0 := hpderiv.continuousAt
  have hpT : Tendsto p (nhds 0)
      (nhds (sixNodeOneFaceWeightChartOrigin alpha)) := by
    simpa only [hpzero] using hpcont.tendsto
  let lower : ℝ → ℝ := fun q ↦
    sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p q)
  let upper : ℝ → ℝ := fun q ↦
    sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p q)
  obtain ⟨hlowerA, hupperA⟩ :=
    analyticAt_sixNodeOneFaceCurrentRoots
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
          (by simpa only [hweightq] using data.regular.2.1))
      (by
        change sixNodeOneFaceCurrentLowerRoot lam base alpha pivot (p q) <
          sixNodeOneFaceCurrentUpperRoot lam base alpha pivot (p q) at horder
        exact horder)
  refine {
    positive := by simpa only [hweightq] using data.positive
    weight_sum := by simpa only [hweightq] using data.weight_sum
    regular := by simpa only [hweightq] using data.regular
    roots_order := by simpa only [lower, upper] using horder
    recovered_factor := hfactor
    fixed_sheet := by simpa only [hweightq] using data.fixed_sheet
    coprime := by simpa only [hweightq] using data.coprime
    factor_normal_zero := by
      simpa only [hweightq] using data.factor_normal_zero }

end SixNodeCubicGcdSplitRootData

end

end ProofProject
