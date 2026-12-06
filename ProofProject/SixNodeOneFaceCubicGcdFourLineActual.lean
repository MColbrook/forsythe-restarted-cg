module

public import ProofProject.SixNodeOneFaceCubicGcdFourLineChart
public import ProofProject.SixNodeOneFaceEndpointTransverseProductCoprime
public import ProofProject.SixNodePositiveCubicGcdFourLineActual

@[expose] public section


/-!
# Actual fixed-factor allocations on the signed one-face four-line chart

The free passive coordinates are the linear coefficient of the recovered
quadratic and the signed missing amplitude. Its constant coefficient is
chosen so that the reconstructed deleted weight is exactly the square of
that amplitude. On each of the four cubic-allocation lines the fixed-factor
reconstruction therefore gives a zero-normal point of the signed one-face chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 7000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Denominator that converts a desired deleted mass into the constant
coefficient of the recovered quadratic. -/
def oneFaceRootKEndpointDenominator
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam : Fin 6 → ℝ) (alpha : Fin 6)
    (p : SixNodeOneFaceCubicGcdRootKSource) : ℝ :=
  sixNodeNodalWeight lam alpha *
    (d.oppositeCubic p.1.1).eval (lam alpha)

/-- The monic recovered quadratic with prescribed linear displacement and
deleted mass. -/
def oneFaceRootKRecoveredQuadratic
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (p : SixNodeOneFaceCubicGcdRootKSource) : Polynomial ℝ :=
  sixNodeExplicitRecoveredQuadratic lam base +
    C (p.2 ^ 2 / d.oneFaceRootKEndpointDenominator lam alpha p -
      p.1.2 * lam alpha) + C p.1.2 * X

/-- Current and swapped fixed-factor weights for the signed one-face state. -/
def oneFaceRootKFixedFactorWeight
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (p : SixNodeOneFaceCubicGcdRootKSource) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.oneFaceRootKRecoveredQuadratic lam base alpha p)
    (d.oppositeCubic p.1.1)

def oneFaceRootKFixedFactorWeightSwap
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (p : SixNodeOneFaceCubicGcdRootKSource) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.oneFaceRootKRecoveredQuadratic lam base alpha p)
    (d.positiveCubic p.1.1)

private theorem positiveCubic_eval_contDiffAt_oneFace
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (x : ℝ) :
    ContDiffAt ℝ ⊤ (fun q ↦ (d.positiveCubic q).eval x) 0 := by
  simp only [positiveCubic, eval_mul, eval_sub, eval_X, eval_C]
  have h₀ : ContDiffAt ℝ ⊤ (fun q : Fin 3 → ℝ ↦ d.root (q 0) 0) 0 := by
    change ContDiffAt ℝ ⊤
      ((fun t : ℝ ↦ d.root t 0) ∘ fun q : Fin 3 → ℝ ↦ q 0) 0
    exact (d.root_analyticAt 0).contDiffAt.comp 0 (by fun_prop)
  have h₁ : ContDiffAt ℝ ⊤ (fun q : Fin 3 → ℝ ↦ d.root (q 1) 2) 0 := by
    change ContDiffAt ℝ ⊤
      ((fun t : ℝ ↦ d.root t 2) ∘ fun q : Fin 3 → ℝ ↦ q 1) 0
    exact (d.root_analyticAt 2).contDiffAt.comp 0 (by fun_prop)
  have h₂ : ContDiffAt ℝ ⊤ (fun q : Fin 3 → ℝ ↦ d.root (q 2) 4) 0 := by
    change ContDiffAt ℝ ⊤
      ((fun t : ℝ ↦ d.root t 4) ∘ fun q : Fin 3 → ℝ ↦ q 2) 0
    exact (d.root_analyticAt 4).contDiffAt.comp 0 (by fun_prop)
  exact ((contDiffAt_const.sub h₀).mul
    (contDiffAt_const.sub h₁)).mul (contDiffAt_const.sub h₂)

private theorem oppositeCubic_eval_contDiffAt_oneFace
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (x : ℝ) :
    ContDiffAt ℝ ⊤ (fun q ↦ (d.oppositeCubic q).eval x) 0 := by
  change ContDiffAt ℝ ⊤
    ((fun q ↦ (d.positiveCubic q).eval x) ∘ fun q : Fin 3 → ℝ ↦ -q) 0
  have hout : ContDiffAt ℝ ⊤
      (fun q ↦ (d.positiveCubic q).eval x) (-((0 : Fin 3 → ℝ))) := by
    simpa using d.positiveCubic_eval_contDiffAt_oneFace x
  simpa only [oppositeCubic] using hout.comp 0 (by fun_prop)

theorem oneFaceRootKEndpointDenominator_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam : Fin 6 → ℝ) (alpha : Fin 6) :
    ContDiffAt ℝ ⊤ (d.oneFaceRootKEndpointDenominator lam alpha) 0 := by
  exact contDiffAt_const.mul
    ((d.oppositeCubic_eval_contDiffAt_oneFace (lam alpha)).comp
      (f := fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.1.1) 0
      (by fun_prop))

theorem oneFaceRootKEndpointDenominator_zero_ne
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hlam : Function.Injective lam)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : d.oppositeCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceRootKEndpointDenominator lam alpha 0 ≠ 0 := by
  unfold oneFaceRootKEndpointDenominator
  change sixNodeNodalWeight lam alpha *
    (d.oppositeCubic (0 : Fin 3 → ℝ)).eval (lam alpha) ≠ 0
  rw [hQzero]
  exact sixNodeOneFaceEndpointFixedDenominator_ne_zero
    (alpha := alpha) hlam henergy hfixed

theorem oneFaceRootKRecoveredQuadratic_isMonicOfDegree
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hK : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2)
    (p : SixNodeOneFaceCubicGcdRootKSource) :
    (d.oneFaceRootKRecoveredQuadratic lam base alpha p).IsMonicOfDegree 2 := by
  unfold oneFaceRootKRecoveredQuadratic
  have hconst : (C (p.2 ^ 2 /
      d.oneFaceRootKEndpointDenominator lam alpha p -
        p.1.2 * lam alpha) : Polynomial ℝ).natDegree < 2 := by
    rw [natDegree_C]
    norm_num
  have hlinear : (C p.1.2 * X : Polynomial ℝ).natDegree < 2 := by
    calc
      (C p.1.2 * X : Polynomial ℝ).natDegree ≤ 1 := by
        simpa only [pow_one] using
          (natDegree_C_mul_X_pow_le p.1.2 1)
      _ < 2 := by norm_num
  exact (hK.add_right hconst).add_right hlinear

@[simp]
theorem oneFaceRootKRecoveredQuadratic_coeff_one
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (p : SixNodeOneFaceCubicGcdRootKSource) :
    (d.oneFaceRootKRecoveredQuadratic lam base alpha p).coeff 1 =
      (sixNodeExplicitRecoveredQuadratic lam base).coeff 1 + p.1.2 := by
  simp [oneFaceRootKRecoveredQuadratic]

@[simp]
theorem oneFaceRootKRecoveredQuadratic_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6) :
    d.oneFaceRootKRecoveredQuadratic lam base alpha 0 =
      sixNodeExplicitRecoveredQuadratic lam base := by
  simp [oneFaceRootKRecoveredQuadratic]

theorem oneFaceRootKRecoveredQuadratic_eval_alpha
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (p : SixNodeOneFaceCubicGcdRootKSource) :
    (d.oneFaceRootKRecoveredQuadratic lam base alpha p).eval (lam alpha) =
      p.2 ^ 2 / d.oneFaceRootKEndpointDenominator lam alpha p := by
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
  simp [oneFaceRootKRecoveredQuadratic, hKalpha]

theorem oneFaceRootKRecoveredQuadratic_eval_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceRootKEndpointDenominator lam alpha 0 ≠ 0)
    (x : ℝ) :
    ContDiffAt ℝ ⊤ (fun p ↦
      (d.oneFaceRootKRecoveredQuadratic lam base alpha p).eval x) 0 := by
  unfold oneFaceRootKRecoveredQuadratic
  simp only [eval_add, eval_C, eval_mul, eval_X]
  have hnum : ContDiffAt ℝ ⊤ (fun p :
      SixNodeOneFaceCubicGcdRootKSource ↦ p.2 ^ 2) 0 := by
    fun_prop
  have hquot : ContDiffAt ℝ ⊤ (fun p :
      SixNodeOneFaceCubicGcdRootKSource ↦
        p.2 ^ 2 / d.oneFaceRootKEndpointDenominator lam alpha p) 0 :=
    hnum.div
      (d.oneFaceRootKEndpointDenominator_contDiffAt lam alpha) hden
  fun_prop

theorem oneFaceRootKFixedFactorWeight_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceRootKEndpointDenominator lam alpha 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (d.oneFaceRootKFixedFactorWeight
      lam base alpha) 0 := by
  rw [contDiffAt_pi]
  intro i
  change ContDiffAt ℝ ⊤ (fun p ↦
    sixNodeNodalWeight lam i *
      (d.oneFaceRootKRecoveredQuadratic lam base alpha p).eval (lam i) *
      (d.oppositeCubic p.1.1).eval (lam i)) 0
  exact (contDiffAt_const.mul
      (d.oneFaceRootKRecoveredQuadratic_eval_contDiffAt
        lam base alpha hden (lam i))).mul
    ((d.oppositeCubic_eval_contDiffAt_oneFace (lam i)).comp
      (f := fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.1.1) 0
      (by fun_prop))

theorem oneFaceRootKFixedFactorWeightSwap_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceRootKEndpointDenominator lam alpha 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (d.oneFaceRootKFixedFactorWeightSwap
      lam base alpha) 0 := by
  rw [contDiffAt_pi]
  intro i
  change ContDiffAt ℝ ⊤ (fun p ↦
    sixNodeNodalWeight lam i *
      (d.oneFaceRootKRecoveredQuadratic lam base alpha p).eval (lam i) *
      (d.positiveCubic p.1.1).eval (lam i)) 0
  exact (contDiffAt_const.mul
      (d.oneFaceRootKRecoveredQuadratic_eval_contDiffAt
        lam base alpha hden (lam i))).mul
    ((d.positiveCubic_eval_contDiffAt_oneFace (lam i)).comp
      (f := fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.1.1) 0
      (by fun_prop))

theorem sum_oneFaceRootKFixedFactorWeight
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hK : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2)
    (p : SixNodeOneFaceCubicGcdRootKSource) :
    ∑ i : Fin 6, d.oneFaceRootKFixedFactorWeight
      lam base alpha p i = 1 :=
  sum_sixNodeFixedFactorWeight_eq_one hlam
    (d.oneFaceRootKRecoveredQuadratic_isMonicOfDegree hK p)
    (d.oppositeCubic_isMonicOfDegree p.1.1)

theorem oneFaceRootKFixedFactorWeight_alpha
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hlam : Function.Injective lam)
    (hbaseAlpha : base alpha = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (p : SixNodeOneFaceCubicGcdRootKSource)
    (hden : d.oneFaceRootKEndpointDenominator lam alpha p ≠ 0) :
    d.oneFaceRootKFixedFactorWeight lam base alpha p alpha = p.2 ^ 2 := by
  unfold oneFaceRootKFixedFactorWeight sixNodeFixedFactorWeight
  rw [d.oneFaceRootKRecoveredQuadratic_eval_alpha
    hlam hbaseAlpha hdet henergy]
  unfold oneFaceRootKEndpointDenominator at hden ⊢
  have hcancel := mul_div_cancel_right₀ (p.2 ^ 2) hden
  convert hcancel using 1 <;> ring

/-- Any smooth fixed-product allocation through the one-face collision is
represented by the signed root/`K` chart and has zero
factor normal. This is the collision-safe bridge used on each of the four
allocation lines. -/
theorem eventually_oneFaceRootKChart_factorNormal_zero_along_fixedProduct
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hQzero : d.oppositeCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    (e : E → SixNodeOneFaceCubicGcdRootKSource) (level : E → ℝ)
    (he : ContDiffAt ℝ ⊤ e 0) (he0 : e 0 = 0)
    (hlevel : ContinuousAt level 0) (hlevel0 : level 0 = 0)
    (hproduct : ∀ᶠ x in nhds 0,
      d.positiveCubic (e x).1.1 * d.oppositeCubic (e x).1.1 =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base - level x ^ 2)) :
    ∀ᶠ x in nhds 0,
      sixNodeExplicitFactorNormal lam
        (sixNodeOneFaceWeight base alpha pivot
          (d.oneFaceRootKChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed (e x))) = 0 := by
  let K : SixNodeOneFaceCubicGcdRootKSource → Polynomial ℝ :=
    d.oneFaceRootKRecoveredQuadratic lam base alpha
  let W₀ : SixNodeOneFaceCubicGcdRootKSource → Fin 6 → ℝ :=
    d.oneFaceRootKFixedFactorWeight lam base alpha
  let W₁ : SixNodeOneFaceCubicGcdRootKSource → Fin 6 → ℝ :=
    d.oneFaceRootKFixedFactorWeightSwap lam base alpha
  let W : E → Fin 6 → ℝ := fun x ↦ W₀ (e x)
  let W₁e : E → Fin 6 → ℝ := fun x ↦ W₁ (e x)
  have hKmono :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hden₀ := d.oneFaceRootKEndpointDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have hW₀diff := d.oneFaceRootKFixedFactorWeight_contDiffAt
    lam base alpha hden₀
  have hW₁diff := d.oneFaceRootKFixedFactorWeightSwap_contDiffAt
    lam base alpha hden₀
  have hWdiff : ContDiffAt ℝ ⊤ W 0 := by
    change ContDiffAt ℝ ⊤
      (d.oneFaceRootKFixedFactorWeight lam base alpha ∘ e) 0
    have hout : ContDiffAt ℝ ⊤
        (d.oneFaceRootKFixedFactorWeight lam base alpha) (e 0) := by
      rw [he0]
      exact hW₀diff
    exact hout.comp (f := e) 0 he
  have hW₁ediff : ContDiffAt ℝ ⊤ W₁e 0 := by
    change ContDiffAt ℝ ⊤
      (d.oneFaceRootKFixedFactorWeightSwap lam base alpha ∘ e) 0
    have hout : ContDiffAt ℝ ⊤
        (d.oneFaceRootKFixedFactorWeightSwap lam base alpha) (e 0) := by
      rw [he0]
      exact hW₁diff
    exact hout.comp (f := e) 0 he
  have hW₀zero : W₀ 0 = base := by
    change sixNodeFixedFactorWeight lam
      (d.oneFaceRootKRecoveredQuadratic lam base alpha 0)
      (d.oppositeCubic (0 : Fin 3 → ℝ)) = base
    rw [d.oneFaceRootKRecoveredQuadratic_zero, hQzero]
    exact sixNodeFixedFactorWeight_explicit_eq_of_regular
      hlam hdet henergy hfixed
  have hfixedZero : d.positiveCubic (0 : Fin 3 → ℝ) *
        d.oppositeCubic 0 =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    rw [hPzero, hQzero]
    exact hfixed
  have hdetArgument : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam
        (sixNodeExplicitRecoveredQuadratic lam base)
        (d.oppositeCubic (0 : Fin 3 → ℝ)))).det ≠ 0 := by
    rw [← d.oneFaceRootKRecoveredQuadratic_zero lam base alpha]
    change (finiteMomentGram 3 lam (W₀ 0)).det ≠ 0
    rw [hW₀zero]
    exact hdet
  have hmapZeroRaw := threeStepWeightMap_fixedFactorWeight
    hlam (d.positiveCubic_isMonicOfDegree 0)
      (d.oppositeCubic_isMonicOfDegree 0) hKmono henergy hfixedZero
      hdetArgument
  have hmapZero : threeStepWeightMap lam (W₀ 0) = W₁ 0 := by
    change threeStepWeightMap lam
      (sixNodeFixedFactorWeight lam
        (d.oneFaceRootKRecoveredQuadratic lam base alpha 0)
        (d.oppositeCubic (0 : Fin 3 → ℝ))) =
      sixNodeFixedFactorWeight lam
        (d.oneFaceRootKRecoveredQuadratic lam base alpha 0)
        (d.positiveCubic (0 : Fin 3 → ℝ))
    rw [d.oneFaceRootKRecoveredQuadratic_zero]
    exact hmapZeroRaw
  have hW₁zero : W₁ 0 = threeStepWeightMap lam base := by
    rw [hW₀zero] at hmapZero
    exact hmapZero.symm
  have hWzero : W 0 = base := by simp [W, he0, hW₀zero]
  have hW₁ezero : W₁e 0 = threeStepWeightMap lam base := by
    simp [W₁e, he0, hW₁zero]
  have hdetEvent : ∀ᶠ x in nhds 0,
      (finiteMomentGram 3 lam (W x)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hWdiff.continuousAt.tendsto
    rw [hWzero] at ht
    simpa only [Function.comp_apply] using
      ht.eventually (eventually_ne_nhds hdet)
  have hdetSwapEvent : ∀ᶠ x in nhds 0,
      (finiteMomentGram 3 lam (W₁e x)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hW₁ediff.continuousAt.tendsto
    rw [hW₁ezero] at ht
    simpa only [Function.comp_apply] using
      ht.eventually (eventually_ne_nhds hdetNext)
  have henergyEvent : ∀ᶠ x in nhds 0,
      threeStepWeightEnergy lam base - level x ^ 2 ≠ 0 := by
    have ht : Tendsto
        (fun x ↦ threeStepWeightEnergy lam base - level x ^ 2)
        (nhds 0)
        (nhds (threeStepWeightEnergy lam base - level 0 ^ 2)) :=
      (continuousAt_const.sub (hlevel.pow 2)).tendsto
    rw [hlevel0, zero_pow (by norm_num), sub_zero] at ht
    exact ht.eventually (eventually_ne_nhds henergy)
  have heT : Tendsto e (nhds 0) (nhds 0) := by
    simpa only [he0] using he.continuousAt.tendsto
  have hdenEvent : ∀ᶠ x in nhds 0,
      d.oneFaceRootKEndpointDenominator lam alpha (e x) ≠ 0 := by
    have hnear : ∀ᶠ p in nhds 0,
        d.oneFaceRootKEndpointDenominator lam alpha p ≠ 0 :=
      (d.oneFaceRootKEndpointDenominator_contDiffAt lam alpha).continuousAt.tendsto
        |>.eventually (eventually_ne_nhds hden₀)
    exact heT.eventually hnear
  have hsumW (x : E) : ∑ i : Fin 6, W x i = 1 := by
    exact d.sum_oneFaceRootKFixedFactorWeight hlam hKmono (e x)
  let z : E → SixNodeOneFaceWeightChartSpace alpha := fun x ↦
    (sixNodeOneFaceRetainedOfWeight base alpha pivot
      hbaseAlpha hap hsum (W x) (hsumW x), (e x).2)
  have hzT : Tendsto z (nhds 0)
      (nhds (sixNodeOneFaceWeightChartOrigin alpha)) := by
    have hret : Tendsto
        (fun x ↦ sixNodeOneFaceRetainedOfWeight base alpha pivot
          hbaseAlpha hap hsum (W x) (hsumW x))
        (nhds 0) (nhds (0 : sixNodeOneFaceRetainedTangent alpha)) := by
      rw [tendsto_subtype_rng]
      change Tendsto
        (fun x ↦ sixNodeOneFaceRetainedRaw base alpha pivot (W x))
        (nhds 0) (nhds (0 : Fin 6 → ℝ))
      have ht := (continuous_sixNodeOneFaceRetainedRaw
        base alpha pivot).continuousAt.tendsto.comp
          hWdiff.continuousAt.tendsto
      rw [hWzero, sixNodeOneFaceRetainedRaw_self hbaseAlpha] at ht
      exact ht
    have hamp : Tendsto (fun x ↦ (e x).2) (nhds 0) (nhds (0 : ℝ)) := by
      change Tendsto (Prod.snd ∘ e) (nhds 0) (nhds (0 : ℝ))
      exact continuousAt_snd.tendsto.comp heT
    change Tendsto
      (fun x ↦ (sixNodeOneFaceRetainedOfWeight base alpha pivot
        hbaseAlpha hap hsum (W x) (hsumW x), (e x).2))
      (nhds 0) (nhds ((0, 0) : SixNodeOneFaceWeightChartSpace alpha))
    exact hret.prodMk_nhds hamp
  have hleft := eventually_sixNodeOneFacePKSignedCoordinateInverse_map
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hleftAlong := hzT.eventually hleft
  filter_upwards [hdenEvent, hdetEvent, hdetSwapEvent, henergyEvent,
    hproduct, hleftAlong] with x hdenx hdetx hdetSwapx hCx hproductx hleftx
  let P := d.positiveCubic (e x).1.1
  let Q := d.oppositeCubic (e x).1.1
  have hKx := d.oneFaceRootKRecoveredQuadratic_isMonicOfDegree
    (alpha := alpha) hKmono (e x)
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (d.positiveCubic_isMonicOfDegree (e x).1.1)
      (d.oppositeCubic_isMonicOfDegree (e x).1.1)
      hKx hCx hproductx
      (by simpa only [W, W₀, oneFaceRootKFixedFactorWeight] using hdetx)
      (by simpa only [W₁e, W₁,
        oneFaceRootKFixedFactorWeightSwap] using hdetSwapx)
  rcases hactual with ⟨_hmass, _hmassSwap, hcanonical, _hcanonicalSwap,
    _henergyW, _henergySwap, _hmap, hKactual, _hKactualSwap, hnormal⟩
  have halpha : W x alpha = (e x).2 ^ 2 := by
    simpa only [W, W₀] using d.oneFaceRootKFixedFactorWeight_alpha
      hlam hbaseAlpha hdet henergy (e x) hdenx
  have hchartW : sixNodeOneFaceWeight base alpha pivot (z x) = W x := by
    change base + sixNodeOneFaceRetainedRaw base alpha pivot (W x) +
        Pi.single alpha ((e x).2 ^ 2) -
          Pi.single pivot ((e x).2 ^ 2) = W x
    rw [← halpha]
    unfold sixNodeOneFaceRetainedRaw
    abel
  have hcanonicalW : sixNodeCanonicalCubic lam (W x) =
      d.positiveCubic (e x).1.1 := by
    simpa only [W, W₀, oneFaceRootKFixedFactorWeight] using hcanonical
  have hKactualW : sixNodeExplicitRecoveredQuadratic lam (W x) =
      d.oneFaceRootKRecoveredQuadratic lam base alpha (e x) := by
    simpa only [W, W₀, oneFaceRootKFixedFactorWeight] using hKactual
  have hnormalW : sixNodeExplicitFactorNormal lam (W x) = 0 := by
    simpa only [W, W₀, oneFaceRootKFixedFactorWeight] using hnormal
  have hcoord : sixNodeOneFacePKSignedCoordinateMap
      lam base alpha pivot (z x) = d.oneFaceRootKStateMap (e x) := by
    apply Prod.ext
    · apply Prod.ext
      · funext j
        change
          (sixNodeCanonicalCubic lam
              (sixNodeOneFaceWeight base alpha pivot (z x))).coeff (j : ℕ) -
              (sixNodeCanonicalCubic lam base).coeff (j : ℕ) =
            (d.positiveCubic (e x).1.1).coeff (j : ℕ) -
              (d.positiveCubic 0).coeff (j : ℕ)
        rw [hchartW, hcanonicalW, hPzero]
      · change
          (sixNodeExplicitRecoveredQuadratic lam
              (sixNodeOneFaceWeight base alpha pivot (z x))).coeff 1 -
              (sixNodeExplicitRecoveredQuadratic lam base).coeff 1 =
            (e x).1.2
        rw [hchartW, hKactualW,
          d.oneFaceRootKRecoveredQuadratic_coeff_one]
        ring
    · rfl
  have hchartEq : d.oneFaceRootKChart
      hlam hap hbaseAlpha hsum hdet henergy hfixed (e x) = z x := by
    rw [oneFaceRootKChart, ← hcoord]
    exact hleftx
  rw [hchartEq, hchartW]
  exact hnormalW

private theorem eventually_oneFaceFourLine_factorNormal_zero_of_fixedProduct
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hQzero : d.oppositeCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    (insert : ((Fin 2 → ℝ) × ℝ) → SixNodeCubicGcdFourLineSource)
    (hinsert : ContDiffAt ℝ ⊤ insert 0) (hinsert0 : insert 0 = 0)
    (hproduct : ∀ᶠ kt in nhds 0,
      d.positiveCubic
          (sixNodeOneFaceCubicGcdFourLineToRootK (insert kt)).1.1 *
        d.oppositeCubic
          (sixNodeOneFaceCubicGcdFourLineToRootK (insert kt)).1.1 =
      sixNodeNodalPolynomial lam +
        C (threeStepWeightEnergy lam base - kt.2 ^ 2)) :
    ∀ᶠ kt in nhds 0,
      sixNodeExplicitFactorNormal lam
        (sixNodeOneFaceWeight base alpha pivot
          (d.oneFaceFourLineChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed (insert kt))) = 0 := by
  have he : ContDiffAt ℝ ⊤
      (fun kt ↦ sixNodeOneFaceCubicGcdFourLineToRootK (insert kt)) 0 :=
    (contDiff_sixNodeOneFaceCubicGcdFourLineToRootK ⊤).contDiffAt.comp
      (f := insert) 0 hinsert
  have he0 : sixNodeOneFaceCubicGcdFourLineToRootK (insert 0) = 0 := by
    rw [hinsert0, sixNodeOneFaceCubicGcdFourLineToRootK_zero]
  have hout := d.eventually_oneFaceRootKChart_factorNormal_zero_along_fixedProduct
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hQzero
      (fun kt ↦ sixNodeOneFaceCubicGcdFourLineToRootK (insert kt))
      (fun kt ↦ kt.2) he he0 continuousAt_snd rfl hproduct
  simpa only [oneFaceFourLineChart] using hout

private theorem oppositeCubic_zero_eq_oneFace_canonicalSwap_of_selfDual
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    d.oppositeCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
  rw [d.oppositeCubic_zero, hPzero, hself]

/-- Zero factor normal on the `a=0,d=0` one-face allocation line. -/
theorem eventually_oneFaceFourLineAC_factorNormal_zero
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      sixNodeExplicitFactorNormal lam
        (sixNodeOneFaceWeight base alpha pivot
          (d.oneFaceFourLineChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed
              (((kt.1, kt.2), 0), kt.2))) = 0 := by
  have hQzero := d.oppositeCubic_zero_eq_oneFace_canonicalSwap_of_selfDual
    hPzero hself
  apply d.eventually_oneFaceFourLine_factorNormal_zero_of_fixedProduct
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hQzero
    (fun kt ↦ (((kt.1, kt.2), 0), kt.2))
  · fun_prop
  · ext <;> simp
  · filter_upwards [d.eventually_fourLineAC_fixedProduct] with kt hkt
    simpa [sixNodeOneFaceCubicGcdFourLineToRootK,
      sixNodeCubicGcdFourLineToRootK] using hkt

/-- Zero factor normal on the `a=0,c=0` one-face allocation line. -/
theorem eventually_oneFaceFourLineAD_factorNormal_zero
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      sixNodeExplicitFactorNormal lam
        (sixNodeOneFaceWeight base alpha pivot
          (d.oneFaceFourLineChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed
              (((kt.1, 0), kt.2), kt.2))) = 0 := by
  have hQzero := d.oppositeCubic_zero_eq_oneFace_canonicalSwap_of_selfDual
    hPzero hself
  apply d.eventually_oneFaceFourLine_factorNormal_zero_of_fixedProduct
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hQzero
    (fun kt ↦ (((kt.1, 0), kt.2), kt.2))
  · fun_prop
  · ext <;> simp
  · filter_upwards [d.eventually_fourLineAD_fixedProduct] with kt hkt
    simpa [sixNodeOneFaceCubicGcdFourLineToRootK,
      sixNodeCubicGcdFourLineToRootK] using hkt

/-- Zero factor normal on the `b=0,c=0` one-face allocation line. -/
theorem eventually_oneFaceFourLineBD_factorNormal_zero
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      sixNodeExplicitFactorNormal lam
        (sixNodeOneFaceWeight base alpha pivot
          (d.oneFaceFourLineChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed
              (((kt.1, 0), kt.2), 0))) = 0 := by
  have hQzero := d.oppositeCubic_zero_eq_oneFace_canonicalSwap_of_selfDual
    hPzero hself
  apply d.eventually_oneFaceFourLine_factorNormal_zero_of_fixedProduct
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hQzero
    (fun kt ↦ (((kt.1, 0), kt.2), 0))
  · fun_prop
  · ext <;> simp
  · filter_upwards [d.eventually_fourLineBD_fixedProduct] with kt hkt
    simpa [sixNodeOneFaceCubicGcdFourLineToRootK,
      sixNodeCubicGcdFourLineToRootK] using hkt

/-- Zero factor normal on the `b=0,d=0` one-face allocation line. -/
theorem eventually_oneFaceFourLineBC_factorNormal_zero
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      sixNodeExplicitFactorNormal lam
        (sixNodeOneFaceWeight base alpha pivot
          (d.oneFaceFourLineChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed
              (((kt.1, kt.2), 0), 0))) = 0 := by
  have hQzero := d.oppositeCubic_zero_eq_oneFace_canonicalSwap_of_selfDual
    hPzero hself
  apply d.eventually_oneFaceFourLine_factorNormal_zero_of_fixedProduct
    hlam hap hbaseAlpha hsum hdet henergy hdetNext hfixed hPzero hQzero
    (fun kt ↦ (((kt.1, kt.2), 0), 0))
  · fun_prop
  · ext <;> simp
  · filter_upwards [d.eventually_fourLineBC_fixedProduct] with kt hkt
    simpa [sixNodeOneFaceCubicGcdFourLineToRootK,
      sixNodeCubicGcdFourLineToRootK] using hkt

end SixNodeCubicGcdSplitRootData

end

end ProofProject
