module

public import ProofProject.SixNodeOneFaceEndpointAllocationPath
public import ProofProject.SixNodeLinearGcdAllocationBranches

@[expose] public section


/-!
# One-face allocation through a linear-gcd collision

At a one-face point the recovered quadratic vanishes at the deleted node.
Along a linear-gcd split of the two cubic factors, add the unique constant
term which makes the deleted weight equal to the allocation parameter.  We
then sample that parameter at `q²`.  The resulting weight curve has zero
first jet, deleted coordinate `q²`, and punctured-coprime cubic factors.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

namespace SixNodeLinearGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r a₀ a₁ b₀ b₁ : ℝ}

/-- Moving normalization denominator at the deleted node. -/
def oneFaceEndpointDenominator
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam : Fin 6 → ℝ) (alpha : Fin 6) (t : ℝ) : ℝ :=
  sixNodeNodalWeight lam alpha *
    (sixNodeLinearGcdRight (d.root t)).eval (lam alpha)

/-- Moving recovered quadratic, normalized so that the deleted reconstructed
weight is `t`. -/
def oneFaceEndpointQuadraticParam
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (t : ℝ) : Polynomial ℝ :=
  sixNodeExplicitRecoveredQuadratic lam base +
    C (t / d.oneFaceEndpointDenominator lam alpha t)

/-- Reconstructed current weight before the signed square substitution. -/
def oneFaceEndpointWeightParam
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (t : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.oneFaceEndpointQuadraticParam lam base alpha t)
    (sixNodeLinearGcdRight (d.root t))

/-- Swapped reconstructed weight on the same moving quadratic. -/
def oneFaceEndpointWeightSwapParam
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (t : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.oneFaceEndpointQuadraticParam lam base alpha t)
    (sixNodeLinearGcdLeft (d.root t))

/-- Signed one-face curve.  Squaring the splitting parameter makes its first
jet vanish while retaining punctured coprimality. -/
def oneFaceEndpointWeightCurve
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (q : ℝ) : Fin 6 → ℝ :=
  d.oneFaceEndpointWeightParam lam base alpha (q ^ 2)

/-- Swapped signed one-face curve. -/
def oneFaceEndpointWeightSwapCurve
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (q : ℝ) : Fin 6 → ℝ :=
  d.oneFaceEndpointWeightSwapParam lam base alpha (q ^ 2)

theorem oneFaceEndpointDenominator_analyticAt
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam : Fin 6 → ℝ) (alpha : Fin 6) :
    AnalyticAt ℝ (d.oneFaceEndpointDenominator lam alpha) 0 := by
  exact analyticAt_const.mul (d.right_eval_analyticAt (lam alpha))

theorem oneFaceEndpointDenominator_zero_ne
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (hlam : Function.Injective lam)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeLinearGcdRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceEndpointDenominator lam alpha 0 ≠ 0 := by
  unfold oneFaceEndpointDenominator
  rw [hQzero]
  exact sixNodeOneFaceEndpointFixedDenominator_ne_zero
    (alpha := alpha) hlam henergy hfixed

theorem oneFaceEndpointQuadraticParam_eval_analyticAt
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceEndpointDenominator lam alpha 0 ≠ 0)
    (x : ℝ) :
    AnalyticAt ℝ (fun t ↦
      (d.oneFaceEndpointQuadraticParam lam base alpha t).eval x) 0 := by
  unfold oneFaceEndpointQuadraticParam
  simp only [eval_add, eval_C]
  exact analyticAt_const.add
    (analyticAt_id.div (d.oneFaceEndpointDenominator_analyticAt lam alpha) hden)

theorem oneFaceEndpointQuadraticParam_isMonicOfDegree
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hK : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2)
    (t : ℝ) :
    (d.oneFaceEndpointQuadraticParam lam base alpha t).IsMonicOfDegree 2 := by
  apply hK.add_right
  simp

theorem oneFaceEndpointWeightParam_analyticAt
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceEndpointDenominator lam alpha 0 ≠ 0) :
    AnalyticAt ℝ (d.oneFaceEndpointWeightParam lam base alpha) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun t ↦
    sixNodeNodalWeight lam i *
      (d.oneFaceEndpointQuadraticParam lam base alpha t).eval (lam i) *
        (sixNodeLinearGcdRight (d.root t)).eval (lam i)) 0
  exact (analyticAt_const.mul
    (d.oneFaceEndpointQuadraticParam_eval_analyticAt
      lam base alpha hden (lam i))).mul
        (d.right_eval_analyticAt (lam i))

theorem oneFaceEndpointWeightSwapParam_analyticAt
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceEndpointDenominator lam alpha 0 ≠ 0) :
    AnalyticAt ℝ (d.oneFaceEndpointWeightSwapParam lam base alpha) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun t ↦
    sixNodeNodalWeight lam i *
      (d.oneFaceEndpointQuadraticParam lam base alpha t).eval (lam i) *
        (sixNodeLinearGcdLeft (d.root t)).eval (lam i)) 0
  exact (analyticAt_const.mul
    (d.oneFaceEndpointQuadraticParam_eval_analyticAt
      lam base alpha hden (lam i))).mul
        (d.left_eval_analyticAt (lam i))

theorem oneFaceEndpointWeightCurve_analyticAt
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceEndpointDenominator lam alpha 0 ≠ 0) :
    AnalyticAt ℝ (d.oneFaceEndpointWeightCurve lam base alpha) 0 := by
  exact (d.oneFaceEndpointWeightParam_analyticAt lam base alpha hden).comp_of_eq
    (analyticAt_id.pow 2) (by norm_num)

theorem oneFaceEndpointWeightSwapCurve_analyticAt
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceEndpointDenominator lam alpha 0 ≠ 0) :
    AnalyticAt ℝ (d.oneFaceEndpointWeightSwapCurve lam base alpha) 0 := by
  exact
    (d.oneFaceEndpointWeightSwapParam_analyticAt lam base alpha hden).comp_of_eq
      (analyticAt_id.pow 2) (by norm_num)

theorem oneFaceEndpointWeightCurve_hasDerivAt_zero
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceEndpointDenominator lam alpha 0 ≠ 0) :
    HasDerivAt (d.oneFaceEndpointWeightCurve lam base alpha) 0 0 := by
  have hcurve := d.oneFaceEndpointWeightCurve_analyticAt
    lam base alpha hden
  apply hasDerivAt_pi.2
  intro i
  have hiA : AnalyticAt ℝ
      (fun q ↦ d.oneFaceEndpointWeightCurve lam base alpha q i) 0 := by
    rw [analyticAt_pi_iff] at hcurve
    exact hcurve i
  have hiHas := hiA.differentiableAt.hasDerivAt
  have heven : (fun q : ℝ ↦
      d.oneFaceEndpointWeightCurve lam base alpha (-q) i) =ᶠ[nhds 0]
        (fun q ↦ d.oneFaceEndpointWeightCurve lam base alpha q i) :=
    Filter.Eventually.of_forall fun q ↦ by
      simp [oneFaceEndpointWeightCurve]
  have hzero :=
    ProofProject.HasDerivAt.eq_zero_of_eventually_even_at_zero hiHas heven
  simpa only [Pi.zero_apply] using hiHas.congr_deriv hzero

theorem oneFaceEndpointWeightCurve_zero
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeLinearGcdRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceEndpointWeightCurve lam base alpha 0 = base := by
  unfold oneFaceEndpointWeightCurve oneFaceEndpointWeightParam
    oneFaceEndpointQuadraticParam
  norm_num only [zero_pow]
  rw [zero_div, C_0, add_zero]
  rw [hQzero]
  exact sixNodeFixedFactorWeight_explicit_eq_of_regular
    hlam hdet henergy hfixed

theorem oneFaceEndpointWeightSwapCurve_zero
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeLinearGcdLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeLinearGcdRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceEndpointWeightSwapCurve lam base alpha 0 =
      threeStepWeightMap lam base := by
  have hKmono :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hfixedZero : sixNodeLinearGcdLeft (d.root 0) *
        sixNodeLinearGcdRight (d.root 0) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    rw [hPzero, hQzero]
    exact hfixed
  have hweightZero : sixNodeFixedFactorWeight lam
      (sixNodeExplicitRecoveredQuadratic lam base)
      (sixNodeLinearGcdRight (d.root 0)) = base := by
    rw [hQzero]
    exact sixNodeFixedFactorWeight_explicit_eq_of_regular
      hlam hdet henergy hfixed
  have hdetWeight : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam
        (sixNodeExplicitRecoveredQuadratic lam base)
        (sixNodeLinearGcdRight (d.root 0)))).det ≠ 0 := by
    rw [hweightZero]
    exact hdet
  have hmapRaw := threeStepWeightMap_fixedFactorWeight
    hlam (sixNodeLinearGcdLeft_isMonicOfDegree (d.root 0))
      (sixNodeLinearGcdRight_isMonicOfDegree (d.root 0))
      hKmono henergy hfixedZero hdetWeight
  have hmap : threeStepWeightMap lam
        (d.oneFaceEndpointWeightCurve lam base alpha 0) =
      d.oneFaceEndpointWeightSwapCurve lam base alpha 0 := by
    simpa [oneFaceEndpointWeightCurve, oneFaceEndpointWeightSwapCurve,
      oneFaceEndpointWeightParam, oneFaceEndpointWeightSwapParam,
      oneFaceEndpointQuadraticParam] using hmapRaw
  rw [d.oneFaceEndpointWeightCurve_zero hlam hdet henergy hfixed hQzero]
    at hmap
  exact hmap.symm

theorem eventually_oneFaceEndpointWeightCurve_alpha
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hden : d.oneFaceEndpointDenominator lam alpha 0 ≠ 0) :
    ∀ᶠ q in nhds 0,
      d.oneFaceEndpointWeightCurve lam base alpha q alpha = q ^ 2 := by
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
      d.oneFaceEndpointDenominator lam alpha t ≠ 0 :=
    (d.oneFaceEndpointDenominator_analyticAt lam alpha).continuousAt.tendsto
      |>.eventually (eventually_ne_nhds hden)
  have hsqT : Tendsto (fun q : ℝ ↦ q ^ 2) (nhds 0) (nhds 0) := by
    have hsqC : ContinuousAt (fun q : ℝ ↦ q ^ 2) 0 :=
      continuousAt_id.pow 2
    convert hsqC.tendsto using 1 <;> norm_num
  filter_upwards [hsqT.eventually hdenEvent] with q hdenq
  unfold oneFaceEndpointWeightCurve oneFaceEndpointWeightParam
    oneFaceEndpointQuadraticParam sixNodeFixedFactorWeight
  simp only [eval_add, eval_C, hKalpha, zero_add]
  unfold oneFaceEndpointDenominator at hdenq ⊢
  have hcancel := mul_div_cancel_right₀ (q ^ 2) hdenq
  convert hcancel using 1 <;> ring

theorem sum_oneFaceEndpointWeightCurve_eq_one
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hK : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2)
    (q : ℝ) :
    ∑ i : Fin 6, d.oneFaceEndpointWeightCurve lam base alpha q i = 1 := by
  exact sum_sixNodeFixedFactorWeight_eq_one hlam
    (d.oneFaceEndpointQuadraticParam_isMonicOfDegree hK (q ^ 2))
    (sixNodeLinearGcdRight_isMonicOfDegree (d.root (q ^ 2)))

/-- Actual fixed-sheet information carried by the punctured one-face
linear-gcd allocation. -/
structure SixNodeOneFaceLinearGcdAllocationActualData
    (d : SixNodeLinearGcdSplitRootData D C₀ r a₀ a₁ b₀ b₁)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) (q : ℝ) : Prop where
  positive : ∀ i, 0 < d.oneFaceEndpointWeightCurve lam base alpha q i
  weight_sum :
    ∑ i : Fin 6, d.oneFaceEndpointWeightCurve lam base alpha q i = 1
  regular :
    (finiteMomentGram 3 lam
        (d.oneFaceEndpointWeightCurve lam base alpha q)).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (d.oneFaceEndpointWeightCurve lam base alpha q) ≠ 0 ∧
      (finiteMomentGram 3 lam
        (threeStepWeightMap lam
          (d.oneFaceEndpointWeightCurve lam base alpha q))).det ≠ 0 ∧
      threeStepWeightEnergy lam
        (threeStepWeightMap lam
          (d.oneFaceEndpointWeightCurve lam base alpha q)) ≠ 0
  fixed_sheet :
    sixNodeCanonicalCubic lam
          (d.oneFaceEndpointWeightCurve lam base alpha q) *
        sixNodeCanonicalCubic lam
          (threeStepWeightMap lam
            (d.oneFaceEndpointWeightCurve lam base alpha q)) =
      sixNodeNodalPolynomial lam +
        C (threeStepWeightEnergy lam
          (d.oneFaceEndpointWeightCurve lam base alpha q))
  coprime : IsCoprime
    (sixNodeCanonicalCubic lam
      (d.oneFaceEndpointWeightCurve lam base alpha q))
    (sixNodeCanonicalCubic lam
      (threeStepWeightMap lam
        (d.oneFaceEndpointWeightCurve lam base alpha q)))
  factor_normal_zero :
    sixNodeExplicitFactorNormal lam
      (d.oneFaceEndpointWeightCurve lam base alpha q) = 0

/-- Near a regular one-face linear-gcd collision, every positive signed
parameter gives an actual positive coprime fixed-sheet point. -/
theorem eventually_oneFaceLinearGcdAllocationActualData
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeLinearGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r a₀ a₁ b₀ b₁)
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
    (hPzero : sixNodeLinearGcdLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeLinearGcdRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ q in nhds 0, 0 < q →
      SixNodeOneFaceLinearGcdAllocationActualData
        d lam base alpha q := by
  let W : ℝ → Fin 6 → ℝ := d.oneFaceEndpointWeightCurve lam base alpha
  let W₁ : ℝ → Fin 6 → ℝ :=
    d.oneFaceEndpointWeightSwapCurve lam base alpha
  have hKmono :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hden := d.oneFaceEndpointDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have hWA : AnalyticAt ℝ W 0 := by
    simpa only [W] using
      d.oneFaceEndpointWeightCurve_analyticAt lam base alpha hden
  have hW₁A : AnalyticAt ℝ W₁ 0 := by
    simpa only [W₁] using
      d.oneFaceEndpointWeightSwapCurve_analyticAt lam base alpha hden
  have hWzero : W 0 = base := by
    simpa only [W] using
      d.oneFaceEndpointWeightCurve_zero hlam hdet henergy hfixed hQzero
  have hW₁zero : W₁ 0 = threeStepWeightMap lam base := by
    simpa only [W₁] using
      d.oneFaceEndpointWeightSwapCurve_zero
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
  have halphaEvent := d.eventually_oneFaceEndpointWeightCurve_alpha
    hlam hbaseAlpha hdet henergy hden
  have hCEvent : ∀ᶠ q in nhds 0,
      threeStepWeightEnergy lam base - (q ^ 2) ^ 2 ≠ 0 := by
    have hc : ContinuousAt (fun q : ℝ ↦
        threeStepWeightEnergy lam base - (q ^ 2) ^ 2) 0 :=
      continuousAt_const.sub ((continuousAt_id.pow 2).pow 2)
    have hCzero : threeStepWeightEnergy lam base - ((0 : ℝ) ^ 2) ^ 2 ≠ 0 := by
      simpa using henergy
    exact hc.tendsto.eventually (eventually_ne_nhds hCzero)
  have hsqT : Tendsto (fun q : ℝ ↦ q ^ 2) (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (fun q : ℝ ↦ q ^ 2) 0 := continuousAt_id.pow 2
    convert hc.tendsto using 1 <;> norm_num
  have hfixedEvent : ∀ᶠ q in nhds 0,
      sixNodeLinearGcdLeft (d.root (q ^ 2)) *
          sixNodeLinearGcdRight (d.root (q ^ 2)) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base - (q ^ 2) ^ 2) := by
    exact hsqT.eventually d.eventually_allocations_fixedProduct
  have hcoprimeEvent : ∀ᶠ q in nhds 0, q ≠ 0 →
      IsCoprime (sixNodeLinearGcdLeft (d.root (q ^ 2)))
        (sixNodeLinearGcdRight (d.root (q ^ 2))) := by
    filter_upwards
      [hsqT.eventually d.eventually_allocations_coprime_of_ne] with q hq
    intro hq0
    exact hq (pow_ne_zero 2 hq0)
  filter_upwards [hdetEvent, hdetSwapEvent, hretainedEvent, halphaEvent,
    hCEvent, hfixedEvent, hcoprimeEvent] with
    q hdetq hdetSwapq hretainedq halphaQ hCq hfixedq hcoprimeq
  intro hq
  let K := d.oneFaceEndpointQuadraticParam lam base alpha (q ^ 2)
  let P := sixNodeLinearGcdLeft (d.root (q ^ 2))
  let Q := sixNodeLinearGcdRight (d.root (q ^ 2))
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (sixNodeLinearGcdLeft_isMonicOfDegree (d.root (q ^ 2)))
      (sixNodeLinearGcdRight_isMonicOfDegree (d.root (q ^ 2)))
      (d.oneFaceEndpointQuadraticParam_isMonicOfDegree hKmono (q ^ 2))
      hCq hfixedq
      (by simpa only [W, oneFaceEndpointWeightCurve,
          oneFaceEndpointWeightParam, K, Q] using hdetq)
      (by simpa only [W₁, oneFaceEndpointWeightSwapCurve,
          oneFaceEndpointWeightSwapParam, K, P] using hdetSwapq)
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
          simpa only [W, oneFaceEndpointWeightCurve,
            oneFaceEndpointWeightParam, P] using hcanonical,
      show threeStepWeightMap lam (W q) = W₁ q by
          simpa only [W, W₁, oneFaceEndpointWeightCurve,
            oneFaceEndpointWeightSwapCurve, oneFaceEndpointWeightParam,
            oneFaceEndpointWeightSwapParam] using hmap,
      show sixNodeCanonicalCubic lam (W₁ q) = Q by
          simpa only [W₁, oneFaceEndpointWeightSwapCurve,
            oneFaceEndpointWeightSwapParam, Q] using hcanonicalSwap,
      show threeStepWeightEnergy lam (W q) =
          threeStepWeightEnergy lam base - (q ^ 2) ^ 2 by
          simpa only [W, oneFaceEndpointWeightCurve,
            oneFaceEndpointWeightParam] using henergyW]
    exact hfixedq
  have hcoprimeActual : IsCoprime
      (sixNodeCanonicalCubic lam (W q))
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q))) := by
    rw [show sixNodeCanonicalCubic lam (W q) = P by
          simpa only [W, oneFaceEndpointWeightCurve,
            oneFaceEndpointWeightParam, P] using hcanonical,
      show threeStepWeightMap lam (W q) = W₁ q by
          simpa only [W, W₁, oneFaceEndpointWeightCurve,
            oneFaceEndpointWeightSwapCurve, oneFaceEndpointWeightParam,
            oneFaceEndpointWeightSwapParam] using hmap,
      show sixNodeCanonicalCubic lam (W₁ q) = Q by
          simpa only [W₁, oneFaceEndpointWeightSwapCurve,
            oneFaceEndpointWeightSwapParam, Q] using hcanonicalSwap]
    exact hcoprimeq hq.ne'
  refine {
    positive := by simpa only [W] using hpositive
    weight_sum := by simpa only [W, oneFaceEndpointWeightCurve,
      oneFaceEndpointWeightParam] using hmass
    regular := ⟨by simpa only [W] using hdetq,
      by simpa only [W, oneFaceEndpointWeightCurve,
          oneFaceEndpointWeightParam] using henergyW.trans_ne hCq,
      ?_, ?_⟩
    fixed_sheet := by simpa only [W] using hfixedActual
    coprime := by simpa only [W] using hcoprimeActual
    factor_normal_zero := by simpa only [W, oneFaceEndpointWeightCurve,
      oneFaceEndpointWeightParam] using hnormal }
  · rw [show threeStepWeightMap lam (W q) = W₁ q by
        simpa only [W, W₁, oneFaceEndpointWeightCurve,
          oneFaceEndpointWeightSwapCurve, oneFaceEndpointWeightParam,
          oneFaceEndpointWeightSwapParam] using hmap]
    exact hdetSwapq
  · rw [show threeStepWeightMap lam (W q) = W₁ q by
        simpa only [W, W₁, oneFaceEndpointWeightCurve,
          oneFaceEndpointWeightSwapCurve, oneFaceEndpointWeightParam,
          oneFaceEndpointWeightSwapParam] using hmap]
    simpa only [W₁, oneFaceEndpointWeightSwapCurve,
      oneFaceEndpointWeightSwapParam] using henergySwap.trans_ne hCq

/-- The punctured one-face linear-gcd allocation supplies the exact signed
path required by the path endpoint theorem. -/
theorem exists_sixNodeOneFaceLinearGcdEndpointCoprimePath
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeLinearGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r a₀ a₁ b₀ b₁)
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
    (hPzero : sixNodeLinearGcdLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeLinearGcdRight (d.root 0) =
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
  let W : ℝ → Fin 6 → ℝ := d.oneFaceEndpointWeightCurve lam base alpha
  have hKmono :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hden := d.oneFaceEndpointDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have hWSum : ∀ q, ∑ i : Fin 6, W q i = 1 := by
    intro q
    simpa only [W] using
      d.sum_oneFaceEndpointWeightCurve_eq_one hlam hKmono q
  have hWzero : W 0 = base := by
    simpa only [W] using
      d.oneFaceEndpointWeightCurve_zero hlam hdet henergy hfixed hQzero
  have hWalpha : ∀ᶠ q in nhds 0, W q alpha = q ^ 2 := by
    simpa only [W] using d.eventually_oneFaceEndpointWeightCurve_alpha
      hlam hbaseAlpha hdet henergy hden
  have hWderiv : HasDerivAt W 0 0 := by
    simpa only [W] using
      d.oneFaceEndpointWeightCurve_hasDerivAt_zero lam base alpha hden
  obtain ⟨p, hpzero, hpderiv, hpsnd, hweight⟩ :=
    exists_sixNodeOneFaceSignedPath_of_weightCurve_eventually
      hbaseAlpha hap hsum W hWSum hWzero hWalpha hWderiv
  have hactual := d.eventually_oneFaceLinearGcdAllocationActualData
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
        change sixNodeLowerRootOfCoefficients
            (fun i : Fin 2 ↦
              (sixNodeExplicitRecoveredQuadratic lam
                (sixNodeOneFaceWeight base alpha pivot (p q))).coeff (i : ℕ)) <
          sixNodeUpperRootOfCoefficients
            (fun i : Fin 2 ↦
              (sixNodeExplicitRecoveredQuadratic lam
                (sixNodeOneFaceWeight base alpha pivot (p q))).coeff (i : ℕ))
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

end SixNodeLinearGcdSplitRootData

end

end ProofProject
