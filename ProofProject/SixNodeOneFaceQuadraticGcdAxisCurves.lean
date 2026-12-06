module

public import ProofProject.SixNodeOneFaceQuadraticGcdHorizontalPreChart
public import ProofProject.SixNodeQuadraticGcdAllocationAxesRegular
public import ProofProject.SixNodeOneFaceSourceAdapter
public import ProofProject.SixNodeOneFaceEndpointTransverseProductCoprime

@[expose] public section


/-!
# Signed one-face allocation axes at a quadratic-gcd collision

For either same or mixed cubic allocation, the free linear coefficient of
the recovered quadratic and the signed missing amplitude are independent.
The constant coefficient is normalized so that fixed-factor reconstruction
has deleted weight exactly `x²`.  These actual zero-normal families are the
two crossing axes of the preliminary signed chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

/-- One free quadratic coefficient, signed amplitude, and one allocation
parameter. -/
abbrev SixNodeOneFaceQuadraticGcdAxisParameter := (ℝ × ℝ) × ℝ

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

def oneFaceSameAxisDenominator
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (alpha : Fin 6)
    (p : SixNodeOneFaceQuadraticGcdAxisParameter) : ℝ :=
  sixNodeNodalWeight lam alpha *
    (sixNodeQuadraticGcdSameRight (d.root p.2)).eval (lam alpha)

def oneFaceMixedAxisDenominator
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (alpha : Fin 6)
    (p : SixNodeOneFaceQuadraticGcdAxisParameter) : ℝ :=
  sixNodeNodalWeight lam alpha *
    (sixNodeQuadraticGcdMixedRight (d.root p.2)).eval (lam alpha)

theorem oneFaceSameAxisDenominator_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (alpha : Fin 6) :
    ContDiffAt ℝ ⊤ (d.oneFaceSameAxisDenominator lam alpha) 0 := by
  exact contDiffAt_const.mul
    ((d.sameRight_eval_analyticAt (lam alpha)).contDiffAt.comp
      (f := fun p : SixNodeOneFaceQuadraticGcdAxisParameter ↦ p.2)
        0 (by fun_prop))

theorem oneFaceMixedAxisDenominator_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (alpha : Fin 6) :
    ContDiffAt ℝ ⊤ (d.oneFaceMixedAxisDenominator lam alpha) 0 := by
  exact contDiffAt_const.mul
    ((d.mixedRight_eval_analyticAt (lam alpha)).contDiffAt.comp
      (f := fun p : SixNodeOneFaceQuadraticGcdAxisParameter ↦ p.2)
        0 (by fun_prop))

theorem oneFaceSameAxisDenominator_zero_ne
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceSameAxisDenominator lam alpha 0 ≠ 0 := by
  unfold oneFaceSameAxisDenominator
  norm_num only [Prod.snd_zero]
  rw [hQzero]
  exact sixNodeOneFaceEndpointFixedDenominator_ne_zero
    (alpha := alpha) hlam henergy hfixed

theorem oneFaceMixedAxisDenominator_zero_ne
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceMixedAxisDenominator lam alpha 0 ≠ 0 := by
  unfold oneFaceMixedAxisDenominator
  norm_num only [Prod.snd_zero]
  rw [d.mixedRight_zero, ← d.sameRight_zero, hQzero]
  exact sixNodeOneFaceEndpointFixedDenominator_ne_zero
    (alpha := alpha) hlam henergy hfixed

/-- Translate `(k,x,u)` to the two free lower coefficients and allocation
parameter of the regular same-allocation family. -/
def oneFaceSameAxisReparam
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (alpha : Fin 6)
    (p : SixNodeOneFaceQuadraticGcdAxisParameter) :
    SixNodePositiveQuadraticGcdAxisParameter :=
  ((p.1.2 ^ 2 / d.oneFaceSameAxisDenominator lam alpha p -
      p.1.1 * lam alpha, p.1.1), p.2)

def oneFaceMixedAxisReparam
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (alpha : Fin 6)
    (p : SixNodeOneFaceQuadraticGcdAxisParameter) :
    SixNodePositiveQuadraticGcdAxisParameter :=
  ((p.1.2 ^ 2 / d.oneFaceMixedAxisDenominator lam alpha p -
      p.1.1 * lam alpha, p.1.1), p.2)

@[simp]
theorem oneFaceSameAxisReparam_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (alpha : Fin 6) :
    d.oneFaceSameAxisReparam lam alpha 0 = 0 := by
  ext <;> simp [oneFaceSameAxisReparam]

@[simp]
theorem oneFaceMixedAxisReparam_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (alpha : Fin 6) :
    d.oneFaceMixedAxisReparam lam alpha 0 = 0 := by
  ext <;> simp [oneFaceMixedAxisReparam]

theorem oneFaceSameAxisReparam_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceSameAxisDenominator lam alpha 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (d.oneFaceSameAxisReparam lam alpha) 0 := by
  have hnum : ContDiffAt ℝ ⊤
      (fun p : SixNodeOneFaceQuadraticGcdAxisParameter ↦ p.1.2 ^ 2) 0 := by
    fun_prop
  have hquot : ContDiffAt ℝ ⊤
      (fun p : SixNodeOneFaceQuadraticGcdAxisParameter ↦
        p.1.2 ^ 2 / d.oneFaceSameAxisDenominator lam alpha p) 0 :=
    hnum.div (d.oneFaceSameAxisDenominator_contDiffAt lam alpha) hden
  exact ((hquot.sub (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop)

theorem oneFaceMixedAxisReparam_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceMixedAxisDenominator lam alpha 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (d.oneFaceMixedAxisReparam lam alpha) 0 := by
  have hnum : ContDiffAt ℝ ⊤
      (fun p : SixNodeOneFaceQuadraticGcdAxisParameter ↦ p.1.2 ^ 2) 0 := by
    fun_prop
  have hquot : ContDiffAt ℝ ⊤
      (fun p : SixNodeOneFaceQuadraticGcdAxisParameter ↦
        p.1.2 ^ 2 / d.oneFaceMixedAxisDenominator lam alpha p) 0 :=
    hnum.div (d.oneFaceMixedAxisDenominator_contDiffAt lam alpha) hden
  exact ((hquot.sub (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop)

def oneFaceSameFreeKWeight
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (p : SixNodeOneFaceQuadraticGcdAxisParameter) : Fin 6 → ℝ :=
  d.positiveSameFreeKWeight lam base
    (d.oneFaceSameAxisReparam lam alpha p)

def oneFaceMixedFreeKWeight
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (p : SixNodeOneFaceQuadraticGcdAxisParameter) : Fin 6 → ℝ :=
  d.positiveMixedFreeKWeight lam base
    (d.oneFaceMixedAxisReparam lam alpha p)

theorem oneFaceSameFreeKWeight_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceSameAxisDenominator lam alpha 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (d.oneFaceSameFreeKWeight lam base alpha) 0 := by
  have hout : ContDiffAt ℝ ⊤ (d.positiveSameFreeKWeight lam base)
      (d.oneFaceSameAxisReparam lam alpha 0) := by
    simpa only [d.oneFaceSameAxisReparam_zero lam alpha] using
      d.positiveSameFreeKWeight_contDiffAt lam base
  exact hout.comp 0 (d.oneFaceSameAxisReparam_contDiffAt lam alpha hden)

theorem oneFaceMixedFreeKWeight_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (alpha : Fin 6)
    (hden : d.oneFaceMixedAxisDenominator lam alpha 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (d.oneFaceMixedFreeKWeight lam base alpha) 0 := by
  have hout : ContDiffAt ℝ ⊤ (d.positiveMixedFreeKWeight lam base)
      (d.oneFaceMixedAxisReparam lam alpha 0) := by
    simpa only [d.oneFaceMixedAxisReparam_zero lam alpha] using
      d.positiveMixedFreeKWeight_contDiffAt lam base
  exact hout.comp 0 (d.oneFaceMixedAxisReparam_contDiffAt lam alpha hden)

theorem sum_oneFaceSameFreeKWeight
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (p : SixNodeOneFaceQuadraticGcdAxisParameter) :
    ∑ i : Fin 6, d.oneFaceSameFreeKWeight lam base alpha p i = 1 :=
  sum_sixNodeFixedFactorWeight_eq_one hlam
    (sixNodePositiveFreeRecoveredQuadratic_isMonicOfDegree lam base _)
    (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root p.2))

theorem sum_oneFaceMixedFreeKWeight
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (p : SixNodeOneFaceQuadraticGcdAxisParameter) :
    ∑ i : Fin 6, d.oneFaceMixedFreeKWeight lam base alpha p i = 1 :=
  sum_sixNodeFixedFactorWeight_eq_one hlam
    (sixNodePositiveFreeRecoveredQuadratic_isMonicOfDegree lam base _)
    (sixNodeQuadraticGcdMixedRight_isMonicOfDegree (d.root p.2))

private theorem explicitRecovered_eval_deleted_eq_zero
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0) :
    (sixNodeExplicitRecoveredQuadratic lam base).eval (lam alpha) = 0 := by
  have hi := sixNode_explicit_recovery_identity_of_regular
    hlam hdet henergy alpha
  rw [hbaseAlpha, zero_mul] at hi
  have hcoeff : threeStepWeightEnergy lam base *
      sixNodeNodalWeight lam alpha ≠ 0 :=
    mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam alpha)
  exact (mul_eq_zero.mp
    (by simpa [mul_assoc] using hi.symm)).resolve_left hcoeff

theorem eventually_oneFaceSameFreeKWeight_alpha
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hden : d.oneFaceSameAxisDenominator lam alpha 0 ≠ 0) :
    ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
      d.oneFaceSameFreeKWeight lam base alpha p alpha = p.1.2 ^ 2 := by
  have hdenEvent : ∀ᶠ p in nhds
      (0 : SixNodeOneFaceQuadraticGcdAxisParameter),
      d.oneFaceSameAxisDenominator lam alpha p ≠ 0 :=
    (d.oneFaceSameAxisDenominator_contDiffAt lam alpha).continuousAt.tendsto
      |>.eventually (eventually_ne_nhds hden)
  have hKalpha := explicitRecovered_eval_deleted_eq_zero
    hlam hbaseAlpha hdet henergy
  have hKmono := sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
    hlam hdet henergy
  have hKcoeff := monicQuadratic_eval_eq_coefficients
    hKmono (lam alpha)
  rw [hKalpha] at hKcoeff
  filter_upwards [hdenEvent] with p hdenp
  let k : Fin 2 → ℝ :=
    ![(d.oneFaceSameAxisReparam lam alpha p).1.1,
      (d.oneFaceSameAxisReparam lam alpha p).1.2]
  have hfreeEvalRaw := monicQuadratic_eval_eq_coefficients
    (sixNodePositiveFreeRecoveredQuadratic_isMonicOfDegree lam base k)
      (lam alpha)
  have hfreeEval :
      (sixNodePositiveFreeRecoveredQuadratic lam base k).eval (lam alpha) =
        p.1.2 ^ 2 / d.oneFaceSameAxisDenominator lam alpha p := by
    rw [hfreeEvalRaw]
    change lam alpha ^ 2 +
        (sixNodePositiveFreeRecoveredQuadratic lam base k).coeff
            ((1 : Fin 2) : ℕ) * lam alpha +
          (sixNodePositiveFreeRecoveredQuadratic lam base k).coeff
            ((0 : Fin 2) : ℕ) = _
    rw [sixNodePositiveFreeRecoveredQuadratic_coeff,
      sixNodePositiveFreeRecoveredQuadratic_coeff]
    simp only [k, oneFaceSameAxisReparam, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num at hKcoeff ⊢
    linarith [hKcoeff]
  unfold oneFaceSameFreeKWeight positiveSameFreeKWeight
    sixNodeFixedFactorWeight
  change sixNodeNodalWeight lam alpha *
      (sixNodePositiveFreeRecoveredQuadratic lam base k).eval (lam alpha) *
        (sixNodeQuadraticGcdSameRight (d.root p.2)).eval (lam alpha) = _
  rw [hfreeEval]
  unfold oneFaceSameAxisDenominator at hdenp ⊢
  have hcancel := mul_div_cancel_right₀ (p.1.2 ^ 2) hdenp
  convert hcancel using 1 <;> ring

theorem eventually_oneFaceMixedFreeKWeight_alpha
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hden : d.oneFaceMixedAxisDenominator lam alpha 0 ≠ 0) :
    ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
      d.oneFaceMixedFreeKWeight lam base alpha p alpha = p.1.2 ^ 2 := by
  have hdenEvent : ∀ᶠ p in nhds
      (0 : SixNodeOneFaceQuadraticGcdAxisParameter),
      d.oneFaceMixedAxisDenominator lam alpha p ≠ 0 :=
    (d.oneFaceMixedAxisDenominator_contDiffAt lam alpha).continuousAt.tendsto
      |>.eventually (eventually_ne_nhds hden)
  have hKalpha := explicitRecovered_eval_deleted_eq_zero
    hlam hbaseAlpha hdet henergy
  have hKmono := sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
    hlam hdet henergy
  have hKcoeff := monicQuadratic_eval_eq_coefficients
    hKmono (lam alpha)
  rw [hKalpha] at hKcoeff
  filter_upwards [hdenEvent] with p hdenp
  let k : Fin 2 → ℝ :=
    ![(d.oneFaceMixedAxisReparam lam alpha p).1.1,
      (d.oneFaceMixedAxisReparam lam alpha p).1.2]
  have hfreeEvalRaw := monicQuadratic_eval_eq_coefficients
    (sixNodePositiveFreeRecoveredQuadratic_isMonicOfDegree lam base k)
      (lam alpha)
  have hfreeEval :
      (sixNodePositiveFreeRecoveredQuadratic lam base k).eval (lam alpha) =
        p.1.2 ^ 2 / d.oneFaceMixedAxisDenominator lam alpha p := by
    rw [hfreeEvalRaw]
    change lam alpha ^ 2 +
        (sixNodePositiveFreeRecoveredQuadratic lam base k).coeff
            ((1 : Fin 2) : ℕ) * lam alpha +
          (sixNodePositiveFreeRecoveredQuadratic lam base k).coeff
            ((0 : Fin 2) : ℕ) = _
    rw [sixNodePositiveFreeRecoveredQuadratic_coeff,
      sixNodePositiveFreeRecoveredQuadratic_coeff]
    simp only [k, oneFaceMixedAxisReparam, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num at hKcoeff ⊢
    linarith [hKcoeff]
  unfold oneFaceMixedFreeKWeight positiveMixedFreeKWeight
    sixNodeFixedFactorWeight
  change sixNodeNodalWeight lam alpha *
      (sixNodePositiveFreeRecoveredQuadratic lam base k).eval (lam alpha) *
        (sixNodeQuadraticGcdMixedRight (d.root p.2)).eval (lam alpha) = _
  rw [hfreeEval]
  unfold oneFaceMixedAxisDenominator at hdenp ⊢
  have hcancel := mul_div_cancel_right₀ (p.1.2 ^ 2) hdenp
  convert hcancel using 1 <;> ring

theorem eventually_oneFaceSameFreeKWeight_actual
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam)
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
    ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
      sixNodeCanonicalCubic lam
          (d.oneFaceSameFreeKWeight lam base alpha p) =
          sixNodeQuadraticGcdSameLeft (d.root p.2) ∧
        sixNodeExplicitRecoveredQuadratic lam
            (d.oneFaceSameFreeKWeight lam base alpha p) =
          sixNodePositiveFreeRecoveredQuadratic lam base
            ![(d.oneFaceSameAxisReparam lam alpha p).1.1,
              (d.oneFaceSameAxisReparam lam alpha p).1.2] ∧
        sixNodeExplicitFactorNormal lam
            (d.oneFaceSameFreeKWeight lam base alpha p) = 0 := by
  have hactual := d.eventually_positiveSameFreeKWeight_actual_of_regular
    hlam hdet henergy hdetNext hfixed hPzero hQzero
  have hden := d.oneFaceSameAxisDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have ht : Tendsto (d.oneFaceSameAxisReparam lam alpha)
      (nhds 0) (nhds 0) := by
    simpa only [d.oneFaceSameAxisReparam_zero lam alpha] using
      (d.oneFaceSameAxisReparam_contDiffAt lam alpha hden).continuousAt.tendsto
  filter_upwards [ht.eventually hactual] with p hp
  have hparam : (d.oneFaceSameAxisReparam lam alpha p).2 = p.2 := rfl
  rw [hparam] at hp
  simpa only [oneFaceSameFreeKWeight] using hp

theorem eventually_oneFaceMixedFreeKWeight_actual
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam)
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
    ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
      sixNodeCanonicalCubic lam
          (d.oneFaceMixedFreeKWeight lam base alpha p) =
          sixNodeQuadraticGcdMixedLeft (d.root p.2) ∧
        sixNodeExplicitRecoveredQuadratic lam
            (d.oneFaceMixedFreeKWeight lam base alpha p) =
          sixNodePositiveFreeRecoveredQuadratic lam base
            ![(d.oneFaceMixedAxisReparam lam alpha p).1.1,
              (d.oneFaceMixedAxisReparam lam alpha p).1.2] ∧
        sixNodeExplicitFactorNormal lam
            (d.oneFaceMixedFreeKWeight lam base alpha p) = 0 := by
  have hactual := d.eventually_positiveMixedFreeKWeight_actual_of_regular
    hlam hdet henergy hdetNext hfixed hPzero hQzero
  have hden := d.oneFaceMixedAxisDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have ht : Tendsto (d.oneFaceMixedAxisReparam lam alpha)
      (nhds 0) (nhds 0) := by
    simpa only [d.oneFaceMixedAxisReparam_zero lam alpha] using
      (d.oneFaceMixedAxisReparam_contDiffAt lam alpha hden).continuousAt.tendsto
  filter_upwards [ht.eventually hactual] with p hp
  have hparam : (d.oneFaceMixedAxisReparam lam alpha p).2 = p.2 := rfl
  rw [hparam] at hp
  simpa only [oneFaceMixedFreeKWeight] using hp

/-- The same-allocation family, expressed in the signed one-face
chart. The signed coordinate is kept as `x`, rather than replaced by
`sqrt (x^2)`, so that this remains a smooth axis through the zero section. -/
noncomputable def oneFaceSameFreeKCurve
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
    (p : SixNodeOneFaceQuadraticGcdAxisParameter) :
    SixNodeOneFaceWeightChartSpace alpha :=
  (sixNodeOneFaceRetainedOfWeight base alpha pivot hbaseAlpha hap hsum
      (d.oneFaceSameFreeKWeight lam base alpha p)
      (d.sum_oneFaceSameFreeKWeight hlam p),
    p.1.2)

/-- The mixed-allocation family in the same signed chart. -/
noncomputable def oneFaceMixedFreeKCurve
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
    (p : SixNodeOneFaceQuadraticGcdAxisParameter) :
    SixNodeOneFaceWeightChartSpace alpha :=
  (sixNodeOneFaceRetainedOfWeight base alpha pivot hbaseAlpha hap hsum
      (d.oneFaceMixedFreeKWeight lam base alpha p)
      (d.sum_oneFaceMixedFreeKWeight hlam p),
    p.1.2)

theorem eventually_sixNodeOneFaceWeight_oneFaceSameFreeKCurve
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hden : d.oneFaceSameAxisDenominator lam alpha 0 ≠ 0) :
    ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
      sixNodeOneFaceWeight base alpha pivot
          (d.oneFaceSameFreeKCurve
            hlam hbaseAlpha hap hsum p) =
        d.oneFaceSameFreeKWeight lam base alpha p := by
  have halpha := d.eventually_oneFaceSameFreeKWeight_alpha
    hlam hbaseAlpha hdet henergy hden
  filter_upwards [halpha] with p hp
  change base +
      sixNodeOneFaceRetainedRaw base alpha pivot
        (d.oneFaceSameFreeKWeight lam base alpha p) +
        Pi.single alpha (p.1.2 ^ 2) -
          Pi.single pivot (p.1.2 ^ 2) = _
  rw [← hp]
  unfold sixNodeOneFaceRetainedRaw
  abel

theorem eventually_sixNodeOneFaceWeight_oneFaceMixedFreeKCurve
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hden : d.oneFaceMixedAxisDenominator lam alpha 0 ≠ 0) :
    ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
      sixNodeOneFaceWeight base alpha pivot
          (d.oneFaceMixedFreeKCurve
            hlam hbaseAlpha hap hsum p) =
        d.oneFaceMixedFreeKWeight lam base alpha p := by
  have halpha := d.eventually_oneFaceMixedFreeKWeight_alpha
    hlam hbaseAlpha hdet henergy hden
  filter_upwards [halpha] with p hp
  change base +
      sixNodeOneFaceRetainedRaw base alpha pivot
        (d.oneFaceMixedFreeKWeight lam base alpha p) +
        Pi.single alpha (p.1.2 ^ 2) -
          Pi.single pivot (p.1.2 ^ 2) = _
  rw [← hp]
  unfold sixNodeOneFaceRetainedRaw
  abel

theorem oneFaceSameFreeKWeight_zero
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceSameFreeKWeight lam base alpha 0 = base := by
  have hKbase :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  change sixNodeFixedFactorWeight lam
      (sixNodePositiveFreeRecoveredQuadratic lam base
        ![(d.oneFaceSameAxisReparam lam alpha 0).1.1,
          (d.oneFaceSameAxisReparam lam alpha 0).1.2])
      (sixNodeQuadraticGcdSameRight
        (d.root (d.oneFaceSameAxisReparam lam alpha 0).2)) = base
  rw [d.oneFaceSameAxisReparam_zero]
  simp only [Prod.fst_zero, Prod.snd_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hzeroVec : (![0, 0] : Fin 2 → ℝ) = 0 := by
    funext j
    fin_cases j <;> simp
  rw [hzeroVec]
  rw [sixNodePositiveFreeRecoveredQuadratic_zero hKbase, hQzero]
  exact sixNodeFixedFactorWeight_explicit_eq_of_regular
    hlam hdet henergy hfixed

theorem oneFaceMixedFreeKWeight_zero
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.oneFaceMixedFreeKWeight lam base alpha 0 = base := by
  have hKbase :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hQzeroMixed : sixNodeQuadraticGcdMixedRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [d.mixedRight_zero, ← d.sameRight_zero]
    exact hQzero
  change sixNodeFixedFactorWeight lam
      (sixNodePositiveFreeRecoveredQuadratic lam base
        ![(d.oneFaceMixedAxisReparam lam alpha 0).1.1,
          (d.oneFaceMixedAxisReparam lam alpha 0).1.2])
      (sixNodeQuadraticGcdMixedRight
        (d.root (d.oneFaceMixedAxisReparam lam alpha 0).2)) = base
  rw [d.oneFaceMixedAxisReparam_zero]
  simp only [Prod.fst_zero, Prod.snd_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hzeroVec : (![0, 0] : Fin 2 → ℝ) = 0 := by
    funext j
    fin_cases j <;> simp
  rw [hzeroVec]
  rw [sixNodePositiveFreeRecoveredQuadratic_zero hKbase, hQzeroMixed]
  exact sixNodeFixedFactorWeight_explicit_eq_of_regular
    hlam hdet henergy hfixed

theorem tendsto_oneFaceSameFreeKCurve
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    (hden : d.oneFaceSameAxisDenominator lam alpha 0 ≠ 0) :
    Tendsto
      (d.oneFaceSameFreeKCurve
        hlam hbaseAlpha hap hsum) (nhds 0)
      (nhds (sixNodeOneFaceWeightChartOrigin alpha)) := by
  let W := d.oneFaceSameFreeKWeight lam base alpha
  have hWzero : W 0 = base := d.oneFaceSameFreeKWeight_zero
    hlam hdet henergy hfixed hQzero
  have hWt : Tendsto W (nhds 0) (nhds base) := by
    have ht :=
      (d.oneFaceSameFreeKWeight_contDiffAt
        lam base alpha hden).continuousAt.tendsto
    change Tendsto W (nhds 0) (nhds (W 0)) at ht
    rw [hWzero] at ht
    exact ht
  have hret : Tendsto
      (fun p ↦ sixNodeOneFaceRetainedOfWeight base alpha pivot
        hbaseAlpha hap hsum (W p)
          (d.sum_oneFaceSameFreeKWeight hlam p))
      (nhds 0) (nhds (0 : sixNodeOneFaceRetainedTangent alpha)) := by
    rw [tendsto_subtype_rng]
    change Tendsto
      (fun p ↦ sixNodeOneFaceRetainedRaw base alpha pivot (W p))
      (nhds 0) (nhds (0 : Fin 6 → ℝ))
    have ht := (continuous_sixNodeOneFaceRetainedRaw
      base alpha pivot).continuousAt.tendsto.comp hWt
    rw [sixNodeOneFaceRetainedRaw_self hbaseAlpha] at ht
    exact ht
  have hx : Tendsto
      (fun p : SixNodeOneFaceQuadraticGcdAxisParameter ↦ p.1.2)
      (nhds 0) (nhds (0 : ℝ)) :=
    continuousAt_snd.tendsto.comp continuousAt_fst.tendsto
  change Tendsto
    (fun p ↦
      (sixNodeOneFaceRetainedOfWeight base alpha pivot
        hbaseAlpha hap hsum (W p)
          (d.sum_oneFaceSameFreeKWeight hlam p), p.1.2))
    (nhds 0) (nhds ((0, 0) : SixNodeOneFaceWeightChartSpace alpha))
  exact hret.prodMk_nhds hx

theorem tendsto_oneFaceMixedFreeKCurve
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    (hden : d.oneFaceMixedAxisDenominator lam alpha 0 ≠ 0) :
    Tendsto
      (d.oneFaceMixedFreeKCurve
        hlam hbaseAlpha hap hsum) (nhds 0)
      (nhds (sixNodeOneFaceWeightChartOrigin alpha)) := by
  let W := d.oneFaceMixedFreeKWeight lam base alpha
  have hWzero : W 0 = base := d.oneFaceMixedFreeKWeight_zero
    hlam hdet henergy hfixed hQzero
  have hWt : Tendsto W (nhds 0) (nhds base) := by
    have ht :=
      (d.oneFaceMixedFreeKWeight_contDiffAt
        lam base alpha hden).continuousAt.tendsto
    change Tendsto W (nhds 0) (nhds (W 0)) at ht
    rw [hWzero] at ht
    exact ht
  have hret : Tendsto
      (fun p ↦ sixNodeOneFaceRetainedOfWeight base alpha pivot
        hbaseAlpha hap hsum (W p)
          (d.sum_oneFaceMixedFreeKWeight hlam p))
      (nhds 0) (nhds (0 : sixNodeOneFaceRetainedTangent alpha)) := by
    rw [tendsto_subtype_rng]
    change Tendsto
      (fun p ↦ sixNodeOneFaceRetainedRaw base alpha pivot (W p))
      (nhds 0) (nhds (0 : Fin 6 → ℝ))
    have ht := (continuous_sixNodeOneFaceRetainedRaw
      base alpha pivot).continuousAt.tendsto.comp hWt
    rw [sixNodeOneFaceRetainedRaw_self hbaseAlpha] at ht
    exact ht
  have hx : Tendsto
      (fun p : SixNodeOneFaceQuadraticGcdAxisParameter ↦ p.1.2)
      (nhds 0) (nhds (0 : ℝ)) :=
    continuousAt_snd.tendsto.comp continuousAt_fst.tendsto
  change Tendsto
    (fun p ↦
      (sixNodeOneFaceRetainedOfWeight base alpha pivot
        hbaseAlpha hap hsum (W p)
          (d.sum_oneFaceMixedFreeKWeight hlam p), p.1.2))
    (nhds 0) (nhds ((0, 0) : SixNodeOneFaceWeightChartSpace alpha))
  exact hret.prodMk_nhds hx

theorem eventually_oneFaceSameFreeKCurve_coordinates
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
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
    ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
      sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot
          (d.oneFaceSameFreeKCurve
            hlam hbaseAlpha hap hsum p) =
        d.oneFaceCrossedKStateMap
          ((((p.2, 0), 0), p.1.1), p.1.2) := by
  have hden := d.oneFaceSameAxisDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have hweight := d.eventually_sixNodeOneFaceWeight_oneFaceSameFreeKCurve
    hlam hbaseAlpha hap hsum hdet henergy hden
  have hactual := d.eventually_oneFaceSameFreeKWeight_actual
    (alpha := alpha) hlam hdet henergy hdetNext hfixed hPzero hQzero
  have hcrossZero : d.crossedIncomingCubic 0 =
      sixNodeCanonicalCubic lam base := by
    rw [d.crossedIncomingCubic_zero, ← d.sameLeft_zero]
    exact hPzero
  filter_upwards [hweight, hactual] with p hw hp
  apply Prod.ext
  · apply Prod.ext
    · funext j
      change (sixNodeCanonicalCubic lam
            (sixNodeOneFaceWeight base alpha pivot
              (d.oneFaceSameFreeKCurve
                hlam hbaseAlpha hap hsum p))).coeff (j : ℕ) -
          (sixNodeCanonicalCubic lam base).coeff (j : ℕ) =
        (d.crossedIncomingCubic ((p.2, 0), 0)).coeff (j : ℕ) -
          (d.crossedIncomingCubic 0).coeff (j : ℕ)
      rw [hw, hp.1, d.crossedIncomingCubic_same_axis, hcrossZero]
    · change (sixNodeExplicitRecoveredQuadratic lam
            (sixNodeOneFaceWeight base alpha pivot
              (d.oneFaceSameFreeKCurve
                hlam hbaseAlpha hap hsum p))).coeff 1 -
          (sixNodeExplicitRecoveredQuadratic lam base).coeff 1 = p.1.1
      rw [hw, hp.2.1]
      have hcoeff := sixNodePositiveFreeRecoveredQuadratic_coeff lam base
        ![(d.oneFaceSameAxisReparam lam alpha p).1.1,
          (d.oneFaceSameAxisReparam lam alpha p).1.2] (1 : Fin 2)
      norm_num at hcoeff
      rw [hcoeff]
      simp [oneFaceSameAxisReparam]
  · rfl

theorem eventually_oneFaceMixedFreeKCurve_coordinates
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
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
    ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
      sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot
          (d.oneFaceMixedFreeKCurve
            hlam hbaseAlpha hap hsum p) =
        d.oneFaceCrossedKStateMap
          ((((0, p.2), 0), p.1.1), p.1.2) := by
  have hden := d.oneFaceMixedAxisDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have hweight := d.eventually_sixNodeOneFaceWeight_oneFaceMixedFreeKCurve
    hlam hbaseAlpha hap hsum hdet henergy hden
  have hactual := d.eventually_oneFaceMixedFreeKWeight_actual
    (alpha := alpha) hlam hdet henergy hdetNext hfixed hPzero hQzero
  have hcrossZero : d.crossedIncomingCubic 0 =
      sixNodeCanonicalCubic lam base := by
    rw [d.crossedIncomingCubic_zero, ← d.sameLeft_zero]
    exact hPzero
  filter_upwards [hweight, hactual] with p hw hp
  apply Prod.ext
  · apply Prod.ext
    · funext j
      change (sixNodeCanonicalCubic lam
            (sixNodeOneFaceWeight base alpha pivot
              (d.oneFaceMixedFreeKCurve
                hlam hbaseAlpha hap hsum p))).coeff (j : ℕ) -
          (sixNodeCanonicalCubic lam base).coeff (j : ℕ) =
        (d.crossedIncomingCubic ((0, p.2), 0)).coeff (j : ℕ) -
          (d.crossedIncomingCubic 0).coeff (j : ℕ)
      rw [hw, hp.1, d.crossedIncomingCubic_mixed_axis, hcrossZero]
    · change (sixNodeExplicitRecoveredQuadratic lam
            (sixNodeOneFaceWeight base alpha pivot
              (d.oneFaceMixedFreeKCurve
                hlam hbaseAlpha hap hsum p))).coeff 1 -
          (sixNodeExplicitRecoveredQuadratic lam base).coeff 1 = p.1.1
      rw [hw, hp.2.1]
      have hcoeff := sixNodePositiveFreeRecoveredQuadratic_coeff lam base
        ![(d.oneFaceMixedAxisReparam lam alpha p).1.1,
          (d.oneFaceMixedAxisReparam lam alpha p).1.2] (1 : Fin 2)
      norm_num at hcoeff
      rw [hcoeff]
      simp [oneFaceMixedAxisReparam]
  · rfl

theorem eventually_oneFaceHorizontalPreInverse_sameAxis_eq_curve
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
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
    ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
      d.oneFaceHorizontalPreInverse
          hlam hap hbaseAlpha hsum hdet henergy hfixed
          ((p, 0), 0) =
        d.oneFaceSameFreeKCurve
          hlam hbaseAlpha hap hsum p := by
  have hden := d.oneFaceSameAxisDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have hcoord := d.eventually_oneFaceSameFreeKCurve_coordinates
    hlam hbaseAlpha hap hsum hdet henergy hdetNext hfixed hPzero hQzero
  have hcurveT := d.tendsto_oneFaceSameFreeKCurve
    hlam hbaseAlpha hap hsum hdet henergy hfixed hQzero hden
  have hinv := hcurveT.eventually
    (eventually_sixNodeOneFacePKSignedCoordinateInverse_map
      hlam hap hbaseAlpha hsum hdet henergy hfixed)
  filter_upwards [hcoord, hinv] with p hp hinv
  change sixNodeOneFacePKSignedCoordinateInverse
      hlam hap hbaseAlpha hsum hdet henergy hfixed
        (d.oneFaceCrossedKStateMap
          ((((p.2, 0), 0), p.1.1), p.1.2)) =
    d.oneFaceSameFreeKCurve hlam hbaseAlpha hap hsum p
  rw [← hp]
  exact hinv

theorem eventually_oneFaceHorizontalPreInverse_mixedAxis_eq_curve
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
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
    ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
      d.oneFaceHorizontalPreInverse
          hlam hap hbaseAlpha hsum hdet henergy hfixed
          (((p.1, 0), p.2), 0) =
        d.oneFaceMixedFreeKCurve
          hlam hbaseAlpha hap hsum p := by
  have hden := d.oneFaceMixedAxisDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have hcoord := d.eventually_oneFaceMixedFreeKCurve_coordinates
    hlam hbaseAlpha hap hsum hdet henergy hdetNext hfixed hPzero hQzero
  have hcurveT := d.tendsto_oneFaceMixedFreeKCurve
    hlam hbaseAlpha hap hsum hdet henergy hfixed hQzero hden
  have hinv := hcurveT.eventually
    (eventually_sixNodeOneFacePKSignedCoordinateInverse_map
      hlam hap hbaseAlpha hsum hdet henergy hfixed)
  filter_upwards [hcoord, hinv] with p hp hinv
  change sixNodeOneFacePKSignedCoordinateInverse
      hlam hap hbaseAlpha hsum hdet henergy hfixed
        (d.oneFaceCrossedKStateMap
          ((((0, p.2), 0), p.1.1), p.1.2)) =
    d.oneFaceMixedFreeKCurve hlam hbaseAlpha hap hsum p
  rw [← hp]
  exact hinv

theorem eventually_oneFaceHorizontalPreInverse_sameAxis_normals_zero
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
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
    ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
      sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
          (d.oneFaceHorizontalPreInverse
            hlam hap hbaseAlpha hsum hdet henergy hfixed
              ((p, 0), 0)) = 0 ∧
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
          (d.oneFaceHorizontalPreInverse
            hlam hap hbaseAlpha hsum hdet henergy hfixed
              ((p, 0), 0)) = 0 := by
  have hden := d.oneFaceSameAxisDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have heq := d.eventually_oneFaceHorizontalPreInverse_sameAxis_eq_curve
    hlam hbaseAlpha hap hsum hdet henergy hdetNext hfixed hPzero hQzero
  have hweight := d.eventually_sixNodeOneFaceWeight_oneFaceSameFreeKCurve
    hlam hbaseAlpha hap hsum hdet henergy hden
  have hactual := d.eventually_oneFaceSameFreeKWeight_actual
    (alpha := alpha) hlam hdet henergy hdetNext hfixed hPzero hQzero
  filter_upwards [heq, hweight, hactual] with p heq hw hp
  rw [heq]
  have hnormal : sixNodeExplicitFactorNormal lam
      (sixNodeOneFaceWeight base alpha pivot
        (d.oneFaceSameFreeKCurve
          hlam hbaseAlpha hap hsum p)) = 0 := by
    rw [hw]
    exact hp.2.2
  constructor <;>
    simp [sixNodeOneFaceCurrentLowerMovingNormal,
      sixNodeOneFaceCurrentUpperMovingNormal, hnormal]

theorem eventually_oneFaceHorizontalPreInverse_mixedAxis_normals_zero
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbaseAlpha : base alpha = 0)
    (hap : alpha ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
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
    ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
      sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
          (d.oneFaceHorizontalPreInverse
            hlam hap hbaseAlpha hsum hdet henergy hfixed
              (((p.1, 0), p.2), 0)) = 0 ∧
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
          (d.oneFaceHorizontalPreInverse
            hlam hap hbaseAlpha hsum hdet henergy hfixed
              (((p.1, 0), p.2), 0)) = 0 := by
  have hden := d.oneFaceMixedAxisDenominator_zero_ne
    (alpha := alpha) hlam henergy hfixed hQzero
  have heq := d.eventually_oneFaceHorizontalPreInverse_mixedAxis_eq_curve
    hlam hbaseAlpha hap hsum hdet henergy hdetNext hfixed hPzero hQzero
  have hweight := d.eventually_sixNodeOneFaceWeight_oneFaceMixedFreeKCurve
    hlam hbaseAlpha hap hsum hdet henergy hden
  have hactual := d.eventually_oneFaceMixedFreeKWeight_actual
    (alpha := alpha) hlam hdet henergy hdetNext hfixed hPzero hQzero
  filter_upwards [heq, hweight, hactual] with p heq hw hp
  rw [heq]
  have hnormal : sixNodeExplicitFactorNormal lam
      (sixNodeOneFaceWeight base alpha pivot
        (d.oneFaceMixedFreeKCurve
          hlam hbaseAlpha hap hsum p)) = 0 := by
    rw [hw]
    exact hp.2.2
  constructor <;>
    simp [sixNodeOneFaceCurrentLowerMovingNormal,
      sixNodeOneFaceCurrentUpperMovingNormal, hnormal]

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
