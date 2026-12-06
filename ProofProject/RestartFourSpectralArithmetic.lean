module

public import ProofProject.RestartFourCriticalNumericalPackage
public import ProofProject.RestartFourRootDerivatives

@[expose] public section


/-!
# Reduced restart-four spectral arithmetic

This module gives the exact alpha derivative of one reduced tangent-rate
cell and packages the scalar arithmetic entering the theta quadratic. No
numerical certification is performed here.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-!
The two endpoint numerators entering one tangent-rate cell have substantial
common algebra.  Keeping their affine combination as one named expression
preserves that common dependence for interval evaluation; bounding the two
numerators independently is far too lossy for the spectral coefficients.
-/

def restartFourEndpointNumeratorLinearArithmetic
    (q a h0 h1 x y : ℝ) : ℝ :=
  let d0 := restartFourDeltaQuotientArithmetic q h0 h1 0
  let d1 := restartFourDeltaQuotientArithmetic q h0 h1 1
  restartFourEndpointLinearArithmetic
    (restartFourNumeratorPlusArithmetic q a h0 h1 x 0 / d0)
    (restartFourNumeratorPlusArithmetic q a h0 h1 x 1 / d1) y

def restartFourTangentBracketReducedArithmetic
    (q a h0 h1 x y : ℝ) : ℝ :=
  restartFourDeltaPlusArithmetic h0 h1 y *
      restartFourEndpointNumeratorLinearArithmetic q a h0 h1 x y +
    2 * restartFourVCArithmetic x

lemma restartFourTangentRatePlus_eq_bracketReducedArithmetic
    (q a h0 h1 x y : ℝ) :
    restartFourTangentRatePlusArithmetic q a h0 h1 x y
        (restartFourDeltaPlusArithmetic h0 h1 y) =
      (-2 / restartFourC) *
        restartFourTangentBracketReducedArithmetic q a h0 h1 x y := by
  rfl

/-!
## Coefficient-level evaluation of the core factor

Pointwise evaluation of `(P Q - C) / ((X-h₀)(X-h₁))` loses several
digits to dependency.  The source computation instead performs two exact
synthetic divisions and then evaluates the resulting monic sextic.  The
following scalar definitions implement exactly that lower-dimensional DAG.
-/

def restartFourPCoeff0 : ℝ :=
  (-3812196375334383 / 1000000000000000 : ℝ) *
  (-3408184613601878 / 10000000000000000 : ℝ) *
  (15054785540322202 / 10000000000000000 : ℝ) *
  (2190808973956946 / 1000000000000000 : ℝ)

def restartFourPCoeff1 : ℝ :=
  -(((-3812196375334383 / 1000000000000000 : ℝ) *
      (-3408184613601878 / 10000000000000000 : ℝ) *
      (15054785540322202 / 10000000000000000 : ℝ)) +
    ((-3812196375334383 / 1000000000000000 : ℝ) *
      (-3408184613601878 / 10000000000000000 : ℝ) *
      (2190808973956946 / 1000000000000000 : ℝ)) +
    ((-3812196375334383 / 1000000000000000 : ℝ) *
      (15054785540322202 / 10000000000000000 : ℝ) *
      (2190808973956946 / 1000000000000000 : ℝ)) +
    ((-3408184613601878 / 10000000000000000 : ℝ) *
      (15054785540322202 / 10000000000000000 : ℝ) *
      (2190808973956946 / 1000000000000000 : ℝ)))

def restartFourPCoeff2 : ℝ :=
  ((-3812196375334383 / 1000000000000000 : ℝ) *
    (-3408184613601878 / 10000000000000000 : ℝ)) +
  ((-3812196375334383 / 1000000000000000 : ℝ) *
    (15054785540322202 / 10000000000000000 : ℝ)) +
  ((-3812196375334383 / 1000000000000000 : ℝ) *
    (2190808973956946 / 1000000000000000 : ℝ)) +
  ((-3408184613601878 / 10000000000000000 : ℝ) *
    (15054785540322202 / 10000000000000000 : ℝ)) +
  ((-3408184613601878 / 10000000000000000 : ℝ) *
    (2190808973956946 / 1000000000000000 : ℝ)) +
  ((15054785540322202 / 10000000000000000 : ℝ) *
    (2190808973956946 / 1000000000000000 : ℝ))

def restartFourPCoeff3 : ℝ :=
  -((-3812196375334383 / 1000000000000000 : ℝ) +
    (-3408184613601878 / 10000000000000000 : ℝ) +
    (15054785540322202 / 10000000000000000 : ℝ) +
    (2190808973956946 / 1000000000000000 : ℝ))

def restartFourQbarCoeff0 : ℝ :=
  -((-23304189906225 / 10000000000000 : ℝ) *
    (6733921795528344 / 10000000000000000 : ℝ) *
    (4323444838404325 / 1000000000000000 : ℝ))

def restartFourQbarCoeff1 : ℝ :=
  ((-23304189906225 / 10000000000000 : ℝ) *
    (6733921795528344 / 10000000000000000 : ℝ)) +
  ((-23304189906225 / 10000000000000 : ℝ) *
    (4323444838404325 / 1000000000000000 : ℝ)) +
  ((6733921795528344 / 10000000000000000 : ℝ) *
    (4323444838404325 / 1000000000000000 : ℝ))

def restartFourQbarCoeff2 : ℝ :=
  -((-23304189906225 / 10000000000000 : ℝ) +
    (6733921795528344 / 10000000000000000 : ℝ) +
    (4323444838404325 / 1000000000000000 : ℝ))

def restartFourQCoeff0 (q : ℝ) : ℝ :=
  -q * restartFourQbarCoeff0

def restartFourQCoeff1 (q : ℝ) : ℝ :=
  restartFourQbarCoeff0 - q * restartFourQbarCoeff1

def restartFourQCoeff2 (q : ℝ) : ℝ :=
  restartFourQbarCoeff1 - q * restartFourQbarCoeff2

def restartFourQCoeff3 (q : ℝ) : ℝ :=
  restartFourQbarCoeff2 - q

def restartFourFCoeff0 (q : ℝ) : ℝ :=
  restartFourPCoeff0 * restartFourQCoeff0 q - restartFourC

def restartFourFCoeff1 (q : ℝ) : ℝ :=
  restartFourPCoeff0 * restartFourQCoeff1 q +
    restartFourPCoeff1 * restartFourQCoeff0 q

def restartFourFCoeff2 (q : ℝ) : ℝ :=
  restartFourPCoeff0 * restartFourQCoeff2 q +
    restartFourPCoeff1 * restartFourQCoeff1 q +
    restartFourPCoeff2 * restartFourQCoeff0 q

def restartFourFCoeff3 (q : ℝ) : ℝ :=
  restartFourPCoeff0 * restartFourQCoeff3 q +
    restartFourPCoeff1 * restartFourQCoeff2 q +
    restartFourPCoeff2 * restartFourQCoeff1 q +
    restartFourPCoeff3 * restartFourQCoeff0 q

def restartFourFCoeff4 (q : ℝ) : ℝ :=
  restartFourPCoeff0 +
    restartFourPCoeff1 * restartFourQCoeff3 q +
    restartFourPCoeff2 * restartFourQCoeff2 q +
    restartFourPCoeff3 * restartFourQCoeff1 q + restartFourQCoeff0 q

def restartFourFCoeff5 (q : ℝ) : ℝ :=
  restartFourPCoeff1 + restartFourPCoeff2 * restartFourQCoeff3 q +
    restartFourPCoeff3 * restartFourQCoeff2 q + restartFourQCoeff1 q

def restartFourFCoeff6 (q : ℝ) : ℝ :=
  restartFourPCoeff2 + restartFourPCoeff3 * restartFourQCoeff3 q +
    restartFourQCoeff2 q

def restartFourFCoeff7 (q : ℝ) : ℝ :=
  restartFourPCoeff3 + restartFourQCoeff3 q

def restartFourFCoeffEvalArithmetic (q z : ℝ) : ℝ :=
  ((((((((z + restartFourFCoeff7 q) * z + restartFourFCoeff6 q) * z +
      restartFourFCoeff5 q) * z + restartFourFCoeff4 q) * z +
      restartFourFCoeff3 q) * z + restartFourFCoeff2 q) * z +
      restartFourFCoeff1 q) * z + restartFourFCoeff0 q)

def restartFourFQuotientOneSyntheticArithmetic
    (q h0 z : ℝ) : ℝ :=
  let g7 := 1
  let g6 := restartFourFCoeff7 q + h0 * g7
  let g5 := restartFourFCoeff6 q + h0 * g6
  let g4 := restartFourFCoeff5 q + h0 * g5
  let g3 := restartFourFCoeff4 q + h0 * g4
  let g2 := restartFourFCoeff3 q + h0 * g3
  let g1 := restartFourFCoeff2 q + h0 * g2
  let g0 := restartFourFCoeff1 q + h0 * g1
  (((((((g7 * z + g6) * z + g5) * z + g4) * z + g3) * z + g2) * z + g1) * z + g0)

def restartFourDeltaSyntheticArithmetic
    (q h0 h1 z : ℝ) : ℝ :=
  let g7 := 1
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
  ((((((d6 * z + d5) * z + d4) * z + d3) * z + d2) * z + d1) * z + d0)

def restartFourNumeratorSyntheticArithmetic
    (q a h0 h1 x z : ℝ) : ℝ :=
  let da := restartFourDeltaSyntheticArithmetic q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let dz := restartFourDeltaSyntheticArithmetic q h0 h1 z
  restartFourPScaledKernelArithmetic a x z da dx dz *
      restartFourQArithmeticValue q z +
    restartFourPArithmeticValue z *
      restartFourQScaledKernelPlusArithmetic q a x z da dx dz -
    restartFourVCArithmetic x -
    restartFourDirectNormalPlusArithmetic q a x * ((dz - da) / (z - a))

def restartFourEndpointNumeratorLinearSyntheticArithmetic
    (q a h0 h1 x y : ℝ) : ℝ :=
  let d0 := restartFourDeltaSyntheticArithmetic q h0 h1 0
  let d1 := restartFourDeltaSyntheticArithmetic q h0 h1 1
  restartFourEndpointLinearArithmetic
    (restartFourNumeratorSyntheticArithmetic q a h0 h1 x 0 / d0)
    (restartFourNumeratorSyntheticArithmetic q a h0 h1 x 1 / d1) y

def restartFourTangentBracketSyntheticArithmetic
    (q a h0 h1 x y : ℝ) : ℝ :=
  restartFourDeltaPlusArithmetic h0 h1 y *
      restartFourEndpointNumeratorLinearSyntheticArithmetic q a h0 h1 x y +
    2 * restartFourVCArithmetic x

lemma restartFourFCoeffEval_eq_value (q z : ℝ) :
    restartFourFCoeffEvalArithmetic q z =
      restartFourPArithmeticValue z * restartFourQArithmeticValue q z -
        restartFourC := by
  simp [restartFourFCoeffEvalArithmetic, restartFourFCoeff0,
    restartFourFCoeff1, restartFourFCoeff2, restartFourFCoeff3,
    restartFourFCoeff4, restartFourFCoeff5, restartFourFCoeff6,
    restartFourFCoeff7, restartFourQCoeff0, restartFourQCoeff1,
    restartFourQCoeff2, restartFourQCoeff3, restartFourPCoeff0,
    restartFourPCoeff1, restartFourPCoeff2, restartFourPCoeff3,
    restartFourQbarCoeff0, restartFourQbarCoeff1,
    restartFourQbarCoeff2, restartFourPArithmeticValue,
    restartFourQArithmeticValue]
  ring

lemma restartFourFCoeffEval_eq_firstSynthetic
    (q h0 z : ℝ) :
    restartFourFCoeffEvalArithmetic q z =
      (z - h0) * restartFourFQuotientOneSyntheticArithmetic q h0 z +
        restartFourFCoeffEvalArithmetic q h0 := by
  simp [restartFourFCoeffEvalArithmetic,
    restartFourFQuotientOneSyntheticArithmetic]
  ring

lemma restartFourFirstSynthetic_eq_deltaSynthetic
    (q h0 h1 z : ℝ) :
    restartFourFQuotientOneSyntheticArithmetic q h0 z =
      (z - h1) * restartFourDeltaSyntheticArithmetic q h0 h1 z +
        restartFourFQuotientOneSyntheticArithmetic q h0 h1 := by
  simp [restartFourFQuotientOneSyntheticArithmetic,
    restartFourDeltaSyntheticArithmetic]
  ring

lemma restartFourDeltaSynthetic_eq_quotientArithmetic_of_roots
    {q h0 h1 z : ℝ}
    (hf0 : restartFourFCoeffEvalArithmetic q h0 = 0)
    (hf1 : restartFourFCoeffEvalArithmetic q h1 = 0)
    (hh : h1 ≠ h0)
    (hz : (z - h0) * (z - h1) ≠ 0) :
    restartFourDeltaSyntheticArithmetic q h0 h1 z =
      restartFourDeltaQuotientArithmetic q h0 h1 z := by
  have hfirstAtOne := restartFourFCoeffEval_eq_firstSynthetic q h0 h1
  have hqOne : restartFourFQuotientOneSyntheticArithmetic q h0 h1 = 0 := by
    rw [hf0, hf1] at hfirstAtOne
    have hprod : (h1 - h0) *
        restartFourFQuotientOneSyntheticArithmetic q h0 h1 = 0 := by
      linarith
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hh)
  have hfirst := restartFourFCoeffEval_eq_firstSynthetic q h0 z
  have hsecond := restartFourFirstSynthetic_eq_deltaSynthetic q h0 h1 z
  rw [hf0] at hfirst
  rw [hqOne] at hsecond
  simp only [add_zero] at hfirst hsecond
  rw [restartFourDeltaQuotientArithmetic,
    ← restartFourFCoeffEval_eq_value, eq_div_iff hz]
  rw [hsecond] at hfirst
  calc
    restartFourDeltaSyntheticArithmetic q h0 h1 z *
          ((z - h0) * (z - h1)) =
        (z - h0) * ((z - h1) *
          restartFourDeltaSyntheticArithmetic q h0 h1 z) := by ring
    _ = restartFourFCoeffEvalArithmetic q z := hfirst.symm

lemma restartFourFminus_eval_eq_FCoeffEval (q z : ℝ) :
    (restartFourFminus q).eval z = restartFourFCoeffEvalArithmetic q z := by
  rw [restartFourFCoeffEval_eq_value]
  simp only [restartFourFminus, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C]
  rw [← restartFourPScalar_eq_eval, ← restartFourQScalar_eq_eval,
    restartFourPScalar_eq_arithmetic, restartFourQScalar_eq_arithmetic]

theorem restartFourDeltaSynthetic_eq_quotientArithmetic
    {q z : ℝ} (hq : q ∈ restartFourQInterval)
    (hz : (z - restartFourMinusRootBranch q 2) *
        (z - restartFourMinusRootBranch q 5) ≠ 0) :
    restartFourDeltaSyntheticArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) z =
      restartFourDeltaQuotientArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) z := by
  apply restartFourDeltaSynthetic_eq_quotientArithmetic_of_roots
  · rw [← restartFourFminus_eval_eq_FCoeffEval]
    exact restartFourFminus_eval_minusRootBranch hq 2
  · rw [← restartFourFminus_eval_eq_FCoeffEval]
    exact restartFourFminus_eval_minusRootBranch hq 5
  · have hh0 := restartFourCritical_removedZero_mem hq
    have hh1 := restartFourCritical_removedOne_mem hq
    norm_num at hh0 hh1 ⊢
    linarith
  · exact hz

theorem restartFourDeltaSynthetic_alpha_eq_quotientArithmetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) :
    restartFourDeltaSyntheticArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) a =
      restartFourDeltaQuotientArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) a := by
  apply restartFourDeltaSynthetic_eq_quotientArithmetic hq
  apply mul_ne_zero <;> apply sub_ne_zero.mpr
  · have hh := restartFourCritical_removedZero_mem hq
    norm_num [restartFourAlphaInterval] at ha hh ⊢
    linarith
  · have hh := restartFourCritical_removedOne_mem hq
    norm_num [restartFourAlphaInterval] at ha hh ⊢
    linarith

theorem restartFourDeltaSynthetic_zero_eq_quotientArithmetic
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDeltaSyntheticArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) 0 =
      restartFourDeltaQuotientArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) 0 := by
  apply restartFourDeltaSynthetic_eq_quotientArithmetic hq
  apply mul_ne_zero <;> apply sub_ne_zero.mpr
  · have hh := restartFourCritical_removedZero_mem hq
    norm_num at hh ⊢
    linarith
  · have hh := restartFourCritical_removedOne_mem hq
    norm_num at hh ⊢
    linarith

theorem restartFourDeltaSynthetic_one_eq_quotientArithmetic
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDeltaSyntheticArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) 1 =
      restartFourDeltaQuotientArithmetic q
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5) 1 := by
  apply restartFourDeltaSynthetic_eq_quotientArithmetic hq
  apply mul_ne_zero <;> apply sub_ne_zero.mpr
  · have hh := restartFourCritical_removedZero_mem hq
    norm_num at hh ⊢
    linarith
  · have hh := restartFourCritical_removedOne_mem hq
    norm_num at hh ⊢
    linarith

theorem restartFourNumeratorSynthetic_zero_eq_plusArithmetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourNumeratorSyntheticArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) 0 =
      restartFourNumeratorPlusArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) 0 := by
  simp only [restartFourNumeratorSyntheticArithmetic,
    restartFourNumeratorPlusArithmetic]
  rw [restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha,
    restartFourDeltaSynthetic_zero_eq_quotientArithmetic hq]

theorem restartFourNumeratorSynthetic_one_eq_plusArithmetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourNumeratorSyntheticArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) 1 =
      restartFourNumeratorPlusArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g) 1 := by
  simp only [restartFourNumeratorSyntheticArithmetic,
    restartFourNumeratorPlusArithmetic]
  rw [restartFourDeltaSynthetic_alpha_eq_quotientArithmetic hq ha,
    restartFourDeltaSynthetic_one_eq_quotientArithmetic hq]

theorem restartFourTangentBracketSynthetic_eq_reduced
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (h g : Fin 2) :
    restartFourTangentBracketSyntheticArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) =
      restartFourTangentBracketReducedArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h) := by
  simp only [restartFourTangentBracketSyntheticArithmetic,
    restartFourEndpointNumeratorLinearSyntheticArithmetic,
    restartFourTangentBracketReducedArithmetic,
    restartFourEndpointNumeratorLinearArithmetic]
  rw [restartFourDeltaSynthetic_zero_eq_quotientArithmetic hq,
    restartFourDeltaSynthetic_one_eq_quotientArithmetic hq,
    restartFourNumeratorSynthetic_zero_eq_plusArithmetic hq ha,
    restartFourNumeratorSynthetic_one_eq_plusArithmetic hq ha]

/-!
## External-node tangent cells

For spectral work it is much sharper to evaluate the divided kernels at the
external node directly than to evaluate the affine quotient through its two
endpoint values.  The diagonal case uses the exact derivative limit.  The
plus-root relation `P(x) Q(x) = -C` is built into the Q-kernel coordinates
and into the final bracket, eliminating another avoidable dependency.
-/

def restartFourDeltaSyntheticZDerivArithmetic
    (q h0 h1 z : ℝ) : ℝ :=
  let g7 := 1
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
  (((((6 * d6 * z + 5 * d5) * z + 4 * d4) * z + 3 * d3) * z +
      2 * d2) * z + d1)

def restartFourReducedBaseZDerivArithmetic
    (da ra dra dz ddz rz drz a z : ℝ) : ℝ :=
  let n := da / ra * rz - dz
  let dn := da / ra * drz - ddz
  (dn * (restartFourC * (z - a)) - n * restartFourC) /
    (restartFourC * (z - a)) ^ 2

def restartFourPReducedKernelDiagonalSyntheticArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  let da := restartFourDeltaSyntheticArithmetic q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let ddx := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 x
  let pa := restartFourPArithmeticValue a
  let px := restartFourPArithmeticValue x
  let dpx := restartFourPArithmeticDeriv x
  let ux := restartFourReducedBase da pa dx px a x
  let dux := restartFourReducedBaseZDerivArithmetic
    da pa (restartFourPArithmeticDeriv a) dx ddx px dpx a x
  ux * dpx - dux * px - px ^ 2 / restartFourC

def restartFourQReducedKernelDiagonalSyntheticArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  let da := restartFourDeltaSyntheticArithmetic q h0 h1 a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let ddx := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 x
  let qa := restartFourQArithmeticValue q a
  let qx := -restartFourC / restartFourPArithmeticValue x
  let dqx := restartFourQArithmeticDeriv q x
  let ux := restartFourReducedBase da qa dx qx a x
  let dux := restartFourReducedBaseZDerivArithmetic
    da qa (restartFourQArithmeticDeriv q a) dx ddx qx dqx a x
  ux * dqx - dux * qx - qx ^ 2 / restartFourC

def restartFourPReducedKernelOffDiagonalSyntheticArithmetic
    (q a h0 h1 x y : ℝ) : ℝ :=
  restartFourReducedKernel
    (restartFourDeltaSyntheticArithmetic q h0 h1 a)
    (restartFourPArithmeticValue a)
    (restartFourDeltaPlusArithmetic h0 h1 x)
    (restartFourPArithmeticValue x)
    (restartFourDeltaPlusArithmetic h0 h1 y)
    (restartFourPArithmeticValue y) a x y

def restartFourQReducedKernelOffDiagonalSyntheticArithmetic
    (q a h0 h1 x y : ℝ) : ℝ :=
  restartFourReducedKernel
    (restartFourDeltaSyntheticArithmetic q h0 h1 a)
    (restartFourQArithmeticValue q a)
    (restartFourDeltaPlusArithmetic h0 h1 x)
    (-restartFourC / restartFourPArithmeticValue x)
    (restartFourDeltaPlusArithmetic h0 h1 y)
    (-restartFourC / restartFourPArithmeticValue y) a x y

def restartFourTangentBracketDiagonalSyntheticArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  let kp := restartFourPReducedKernelDiagonalSyntheticArithmetic
    q a h0 h1 x
  let kq := restartFourQReducedKernelDiagonalSyntheticArithmetic
    q a h0 h1 x
  let px := restartFourPArithmeticValue x
  let rq := (restartFourDeltaPlusArithmetic h0 h1 x -
    restartFourDeltaSyntheticArithmetic q h0 h1 a) / (x - a)
  4 * restartFourC * kp + 4 * px ^ 2 * kq +
    restartFourVCArithmetic x -
    restartFourDirectNormalPlusArithmetic q a x * rq

def restartFourTangentBracketOffDiagonalSyntheticArithmetic
    (q a h0 h1 x y : ℝ) : ℝ :=
  let kp := restartFourPReducedKernelOffDiagonalSyntheticArithmetic
    q a h0 h1 x y
  let kq := restartFourQReducedKernelOffDiagonalSyntheticArithmetic
    q a h0 h1 x y
  let px := restartFourPArithmeticValue x
  let py := restartFourPArithmeticValue y
  let rq := (restartFourDeltaPlusArithmetic h0 h1 y -
    restartFourDeltaSyntheticArithmetic q h0 h1 a) / (y - a)
  4 * px * (restartFourC * kp / py + py * kq) +
    restartFourVCArithmetic x -
    restartFourDirectNormalPlusArithmetic q a x * rq

def restartFourTangentBracketDiagonalFromCellsArithmetic
    (q a h0 h1 x kp kq : ℝ) : ℝ :=
  let px := restartFourPArithmeticValue x
  let rq := (restartFourDeltaPlusArithmetic h0 h1 x -
    restartFourDeltaSyntheticArithmetic q h0 h1 a) / (x - a)
  4 * restartFourC * kp + 4 * px ^ 2 * kq +
    restartFourVCArithmetic x -
    restartFourDirectNormalPlusArithmetic q a x * rq

def restartFourTangentBracketOffDiagonalFromCellsArithmetic
    (q a h0 h1 x y kp kq : ℝ) : ℝ :=
  let px := restartFourPArithmeticValue x
  let py := restartFourPArithmeticValue y
  let rq := (restartFourDeltaPlusArithmetic h0 h1 y -
    restartFourDeltaSyntheticArithmetic q h0 h1 a) / (y - a)
  4 * px * (restartFourC * kp / py + py * kq) +
    restartFourVCArithmetic x -
    restartFourDirectNormalPlusArithmetic q a x * rq

lemma restartFourTangentBracketDiagonalSynthetic_eq_fromCells
    (q a h0 h1 x : ℝ) :
    restartFourTangentBracketDiagonalSyntheticArithmetic q a h0 h1 x =
      restartFourTangentBracketDiagonalFromCellsArithmetic q a h0 h1 x
        (restartFourPReducedKernelDiagonalSyntheticArithmetic q a h0 h1 x)
        (restartFourQReducedKernelDiagonalSyntheticArithmetic q a h0 h1 x) := by
  rfl

lemma restartFourTangentBracketOffDiagonalSynthetic_eq_fromCells
    (q a h0 h1 x y : ℝ) :
    restartFourTangentBracketOffDiagonalSyntheticArithmetic q a h0 h1 x y =
      restartFourTangentBracketOffDiagonalFromCellsArithmetic q a h0 h1 x y
        (restartFourPReducedKernelOffDiagonalSyntheticArithmetic q a h0 h1 x y)
        (restartFourQReducedKernelOffDiagonalSyntheticArithmetic q a h0 h1 x y) := by
  rfl

def restartFourTangentRatePlusAlphaDerivArithmetic
    (q a h0 h1 x y dy : ℝ) : ℝ :=
  let d0 := restartFourDeltaQuotientArithmetic q h0 h1 0
  let d1 := restartFourDeltaQuotientArithmetic q h0 h1 1
  let dv0 := restartFourNumeratorPlusAlphaDeriv q a h0 h1 x 0 / d0
  let dv1 := restartFourNumeratorPlusAlphaDeriv q a h0 h1 x 1 / d1
  (-2 / restartFourC) *
    (dy * restartFourEndpointLinearArithmetic dv0 dv1 y)

lemma restartFourTangentRatePlusArithmetic_hasDerivAt
    {q a h0 h1 x y dy : ℝ}
    (hden : (a - h0) * (a - h1) ≠ 0)
    (hpa : restartFourPArithmeticValue a ≠ 0)
    (hqa : restartFourQArithmeticValue q a ≠ 0)
    (hxa : x ≠ a) (hzeroa : (0 : ℝ) ≠ a)
    (honea : (1 : ℝ) ≠ a) :
    HasDerivAt
      (fun t ↦ restartFourTangentRatePlusArithmetic
        q t h0 h1 x y dy)
      (restartFourTangentRatePlusAlphaDerivArithmetic
        q a h0 h1 x y dy) a := by
  let d0 := restartFourDeltaQuotientArithmetic q h0 h1 0
  let d1 := restartFourDeltaQuotientArithmetic q h0 h1 1
  have hn0 := restartFourNumeratorPlusArithmetic_hasDerivAt
    hden hpa hqa hxa hzeroa
  have hn1 := restartFourNumeratorPlusArithmetic_hasDerivAt
    hden hpa hqa hxa honea
  have hv0 := hn0.div_const d0
  have hv1 := hn1.div_const d1
  have hlin := restartFourEndpointLinearArithmetic_comp_hasDerivAt
    hv0 hv1 (y := y)
  have h := ((hlin.const_mul dy).add_const
    (2 * restartFourVCArithmetic x)).const_mul (-2 / restartFourC)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    simp only [restartFourTangentRatePlusArithmetic,
      restartFourEndpointLinearArithmetic, d0, d1,
      Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  · simp only [restartFourTangentRatePlusAlphaDerivArithmetic,
      restartFourEndpointLinearArithmetic, d0, d1,
      Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]

lemma restartFourCriticalAlpha_mem_interior
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourCriticalAlpha hb q ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint := by
  rw [restartFourCriticalAlpha_eq_core hb hq]
  exact restartFourCriticalAlphaCore_mem_interior hb hq

private lemma restartFourAlphaInterior_mem
    {a : ℝ}
    (ha : a ∈ Ioo restartFourAlphaLowerEndpoint
      restartFourAlphaUpperEndpoint) :
    a ∈ restartFourAlphaInterval := by
  simpa [restartFourAlphaInterval, restartFourAlphaLowerEndpoint,
    restartFourAlphaUpperEndpoint] using ⟨ha.1.le, ha.2.le⟩

private lemma restartFourAlphaInterior_eventually_mem
    {a : ℝ}
    (ha : a ∈ Ioo restartFourAlphaLowerEndpoint
      restartFourAlphaUpperEndpoint) :
    ∀ᶠ t in nhds a, t ∈ restartFourAlphaInterval := by
  filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
  exact restartFourAlphaInterior_mem ht

theorem restartFourDirectNormal_alphaDeriv_eq_plusArithmetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ Ioo restartFourAlphaLowerEndpoint
      restartFourAlphaUpperEndpoint) (g : Fin 2) :
    deriv (fun t ↦ restartFourDirectNormal q t g) a =
      restartFourDirectNormalPlusAlphaDeriv q a
        (restartFourExternalScalar q g) := by
  have haClosed := restartFourAlphaInterior_mem ha
  have hpa := restartFourPArithmetic_alpha_ne_zero haClosed
  have hqa := restartFourQArithmetic_alpha_ne_zero hq haClosed
  have hxa := restartFourExternalScalar_ne_alpha hq haClosed g
  have hd := restartFourDirectNormalPlusArithmetic_hasDerivAt
    hpa hqa hxa
  have heq :
      (fun t ↦ restartFourDirectNormal q t g) =ᶠ[nhds a]
        (fun t ↦ restartFourDirectNormalPlusArithmetic q t
          (restartFourExternalScalar q g)) := by
    filter_upwards [restartFourAlphaInterior_eventually_mem ha] with t ht
    exact restartFourDirectNormal_eq_plusArithmetic hq ht g
  rw [heq.deriv_eq]
  exact hd.deriv

theorem restartFourDirectTangentRate_alphaDeriv_eq_plusArithmetic
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ Ioo restartFourAlphaLowerEndpoint
      restartFourAlphaUpperEndpoint) (h g : Fin 2) :
    deriv (fun t ↦ restartFourDirectTangentRate q t h g) a =
      restartFourTangentRatePlusAlphaDerivArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q h)) := by
  have haClosed := restartFourAlphaInterior_mem ha
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hden :
      (a - restartFourMinusRootBranch q 2) *
          (a - restartFourMinusRootBranch q 5) ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;>
      norm_num [restartFourAlphaInterval] at haClosed hh0 hh1 ⊢ <;>
      linarith
  have hpa := restartFourPArithmetic_alpha_ne_zero haClosed
  have hqa := restartFourQArithmetic_alpha_ne_zero hq haClosed
  have hxa := restartFourExternalScalar_ne_alpha hq haClosed g
  have hzeroa := restartFourAlpha_ne_zero haClosed
  have honea := restartFourAlpha_ne_one haClosed
  have hd := restartFourTangentRatePlusArithmetic_hasDerivAt
    (y := restartFourExternalScalar q h)
    (dy := restartFourDeltaPlusArithmetic
      (restartFourMinusRootBranch q 2)
      (restartFourMinusRootBranch q 5)
      (restartFourExternalScalar q h))
    hden hpa hqa hxa hzeroa.symm honea.symm
  have heq :
      (fun t ↦ restartFourDirectTangentRate q t h g) =ᶠ[nhds a]
        (fun t ↦ restartFourTangentRatePlusArithmetic q t
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q g)
          (restartFourExternalScalar q h)
          (restartFourDeltaPlusArithmetic
            (restartFourMinusRootBranch q 2)
            (restartFourMinusRootBranch q 5)
            (restartFourExternalScalar q h))) := by
    filter_upwards [restartFourAlphaInterior_eventually_mem ha] with t ht
    exact restartFourDirectTangentRate_eq_plusArithmetic hq ht h g
  rw [heq.deriv_eq]
  exact hd.deriv

def restartFourAmplitudeZeroReducedArithmetic
    (q a h0 h1 x0 x1 : ℝ) : ℝ :=
  2 * restartFourDirectNormalPlusArithmetic q a x1 /
    restartFourDirectionalRatePlusArithmetic q a h0 h1 x0 x1 x0
      (restartFourDeltaPlusArithmetic h0 h1 x0)

def restartFourAmplitudeOneReducedArithmetic
    (q a h0 h1 x0 x1 : ℝ) : ℝ :=
  2 * (-restartFourDirectNormalPlusArithmetic q a x0) /
    restartFourDirectionalRatePlusArithmetic q a h0 h1 x0 x1 x0
      (restartFourDeltaPlusArithmetic h0 h1 x0)

def restartFourKappaReducedArithmetic
    (q a h0 h1 : ℝ) : ℝ :=
  2 * restartFourDeltaQuotientArithmetic q h0 h1 a / restartFourC

def restartFourEllReducedArithmetic
    (q a h0 h1 x : ℝ) : ℝ :=
  (-2 / restartFourC) *
    (restartFourDeltaPlusArithmetic h0 h1 x -
      restartFourDeltaQuotientArithmetic q h0 h1 a) / (x - a)

def restartFourPLinearReducedArithmetic
    (q a h0 h1 x0 x1 : ℝ) : ℝ :=
  restartFourAmplitudeZeroReducedArithmetic q a h0 h1 x0 x1 *
      restartFourDirectNormalPlusAlphaDeriv q a x0 +
    restartFourAmplitudeOneReducedArithmetic q a h0 h1 x0 x1 *
      restartFourDirectNormalPlusAlphaDeriv q a x1

def restartFourGLinearReducedArithmetic
    (q a h0 h1 x0 x1 : ℝ) (h : Fin 2) : ℝ :=
  let y := ![x0, x1] h
  let dy := restartFourDeltaPlusArithmetic h0 h1 y
  restartFourAmplitudeZeroReducedArithmetic q a h0 h1 x0 x1 *
      restartFourTangentRatePlusAlphaDerivArithmetic
        q a h0 h1 x0 y dy +
    restartFourAmplitudeOneReducedArithmetic q a h0 h1 x0 x1 *
      restartFourTangentRatePlusAlphaDerivArithmetic
        q a h0 h1 x1 y dy

def restartFourSigmaReducedArithmetic
    (q a h0 h1 x0 x1 : ℝ) : ℝ :=
  restartFourAmplitudeOneReducedArithmetic q a h0 h1 x0 x1 *
      restartFourTangentRatePlusArithmetic q a h0 h1 x1 x0
        (restartFourDeltaPlusArithmetic h0 h1 x0) +
    restartFourAmplitudeZeroReducedArithmetic q a h0 h1 x0 x1 *
      restartFourTangentRatePlusArithmetic q a h0 h1 x0 x1
        (restartFourDeltaPlusArithmetic h0 h1 x1)

def restartFourTraceReducedArithmetic
    (q a h0 h1 x0 x1 : ℝ) : ℝ :=
  let kappa := restartFourKappaReducedArithmetic q a h0 h1
  let p := restartFourPLinearReducedArithmetic q a h0 h1 x0 x1
  let r := restartFourAmplitudeZeroReducedArithmetic q a h0 h1 x0 x1 *
    restartFourDirectNormalPlusArithmetic q a x0
  let de := restartFourEllReducedArithmetic q a h0 h1 x0 -
    restartFourEllReducedArithmetic q a h0 h1 x1
  let dt := 2 - restartFourSigmaReducedArithmetic q a h0 h1 x0 x1
  kappa * p + r * de + dt

def restartFourConstantReducedArithmetic
    (q a h0 h1 x0 x1 : ℝ) : ℝ :=
  let kappa := restartFourKappaReducedArithmetic q a h0 h1
  let p := restartFourPLinearReducedArithmetic q a h0 h1 x0 x1
  let r := restartFourAmplitudeZeroReducedArithmetic q a h0 h1 x0 x1 *
    restartFourDirectNormalPlusArithmetic q a x0
  let dg := restartFourGLinearReducedArithmetic q a h0 h1 x0 x1 0 -
    restartFourGLinearReducedArithmetic q a h0 h1 x0 x1 1
  let dt := 2 - restartFourSigmaReducedArithmetic q a h0 h1 x0 x1
  kappa * (dt * p - r * dg)

def restartFourDiscriminantReducedArithmetic
    (q a h0 h1 x0 x1 : ℝ) : ℝ :=
  restartFourTraceReducedArithmetic q a h0 h1 x0 x1 ^ 2 -
    4 * restartFourConstantReducedArithmetic q a h0 h1 x0 x1

def restartFourHopfReducedArithmetic
    (q a h0 h1 x0 x1 : ℝ) : ℝ :=
  restartFourTraceReducedArithmetic q a h0 h1 x0 x1 / 2 -
    restartFourDiscriminantReducedArithmetic q a h0 h1 x0 x1 / 4

end

end ProofProject
