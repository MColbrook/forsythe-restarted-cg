module

public import ProofProject.SixNodeTwoFaceCubicGcdFourLineChart
public import ProofProject.SixNodeCompletionSignedEndpointSourceAdapter
public import ProofProject.SixNodeOneFaceEndpointTransverseProductCoprime
public import ProofProject.SixNodePositiveCubicGcdFourLineActual
public import ProofProject.SixNodeSignedSourceActualColonAdapter

@[expose] public section


/-!
# Actual fixed-factor allocations on the signed two-face four-line chart

The two passive coordinates are the signed amplitudes at the two
omitted nodes. Their squares prescribe the two endpoint values of the
recovered monic quadratic, hence determine its affine lower-degree
correction uniquely. The corresponding fixed-factor weights are therefore
represented by the signed two-face chart. On each of the four
cubic allocation lines the factor normal, and consequently both current
moving normals, vanish.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 9000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Denominator converting desired mass at an omitted node into the value
of the recovered quadratic there. -/
def twoFaceRootAmplitudeEndpointDenominator
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam : Fin 6 → ℝ) (i : Fin 6)
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource) : ℝ :=
  sixNodeNodalWeight lam i * (d.oppositeCubic p.1).eval (lam i)

/-- Desired recovered-quadratic value at the first omitted node. -/
def twoFaceRootAmplitudeGammaValue
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam : Fin 6 → ℝ) (gamma : Fin 6)
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource) : ℝ :=
  p.2.1 ^ 2 / d.twoFaceRootAmplitudeEndpointDenominator lam gamma p

/-- Desired recovered-quadratic value at the second omitted node. -/
def twoFaceRootAmplitudeBetaValue
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam : Fin 6 → ℝ) (beta : Fin 6)
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource) : ℝ :=
  p.2.2 ^ 2 / d.twoFaceRootAmplitudeEndpointDenominator lam beta p

/-- Slope of the unique affine correction taking the two prescribed
endpoint values. -/
def twoFaceRootAmplitudeRecoveredSlope
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6)
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource) : ℝ :=
  (d.twoFaceRootAmplitudeBetaValue lam beta p -
      d.twoFaceRootAmplitudeGammaValue lam gamma p) /
    (lam beta - lam gamma)

/-- The monic recovered quadratic whose values at the two omitted nodes
produce exactly the two amplitude squares. -/
def twoFaceRootAmplitudeRecoveredQuadratic
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6)
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource) : Polynomial ℝ :=
  let slope := d.twoFaceRootAmplitudeRecoveredSlope lam gamma beta p
  sixNodeExplicitRecoveredQuadratic lam base +
    C (d.twoFaceRootAmplitudeGammaValue lam gamma p - slope * lam gamma) +
      C slope * X

/-- Current fixed-factor weight reconstructed from the prescribed
quadratic and opposite cubic. -/
def twoFaceRootAmplitudeFixedFactorWeight
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6)
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.twoFaceRootAmplitudeRecoveredQuadratic lam base gamma beta p)
    (d.oppositeCubic p.1)

/-- Swapped fixed-factor weight. -/
def twoFaceRootAmplitudeFixedFactorWeightSwap
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6)
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.twoFaceRootAmplitudeRecoveredQuadratic lam base gamma beta p)
    (d.positiveCubic p.1)

private theorem positiveCubic_eval_contDiffAt_twoFace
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

private theorem oppositeCubic_eval_contDiffAt_twoFace
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (x : ℝ) :
    ContDiffAt ℝ ⊤ (fun q ↦ (d.oppositeCubic q).eval x) 0 := by
  change ContDiffAt ℝ ⊤
    ((fun q ↦ (d.positiveCubic q).eval x) ∘ fun q : Fin 3 → ℝ ↦ -q) 0
  have hout : ContDiffAt ℝ ⊤
      (fun q ↦ (d.positiveCubic q).eval x) (-((0 : Fin 3 → ℝ))) := by
    simpa using d.positiveCubic_eval_contDiffAt_twoFace x
  simpa only [oppositeCubic] using hout.comp 0 (by fun_prop)

theorem twoFaceRootAmplitudeEndpointDenominator_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam : Fin 6 → ℝ) (i : Fin 6) :
    ContDiffAt ℝ ⊤ (d.twoFaceRootAmplitudeEndpointDenominator lam i) 0 := by
  exact contDiffAt_const.mul
    ((d.oppositeCubic_eval_contDiffAt_twoFace (lam i)).comp
      (f := fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦ p.1) 0
      (by fun_prop))

theorem twoFaceRootAmplitudeEndpointDenominator_zero_ne
    {lam base : Fin 6 → ℝ} {i : Fin 6}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hlam : Function.Injective lam)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : d.oppositeCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.twoFaceRootAmplitudeEndpointDenominator lam i 0 ≠ 0 := by
  unfold twoFaceRootAmplitudeEndpointDenominator
  change sixNodeNodalWeight lam i *
    (d.oppositeCubic (0 : Fin 3 → ℝ)).eval (lam i) ≠ 0
  rw [hQzero]
  exact sixNodeOneFaceEndpointFixedDenominator_ne_zero
    (alpha := i) hlam henergy hfixed

private theorem explicitRecoveredQuadratic_eval_deleted_eq_zero
    {lam base : Fin 6 → ℝ} {i : Fin 6}
    (hlam : Function.Injective lam) (hbase : base i = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0) :
    (sixNodeExplicitRecoveredQuadratic lam base).eval (lam i) = 0 := by
  have hi := sixNode_explicit_recovery_identity_of_regular
    hlam hdet henergy i
  rw [hbase, zero_mul] at hi
  have hcoeff : threeStepWeightEnergy lam base *
      sixNodeNodalWeight lam i ≠ 0 :=
    mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam i)
  exact (mul_eq_zero.mp
    (by simpa [mul_assoc] using hi.symm)).resolve_left hcoeff

theorem twoFaceRootAmplitudeRecoveredQuadratic_isMonicOfDegree
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hK : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2)
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource) :
    (d.twoFaceRootAmplitudeRecoveredQuadratic
      lam base gamma beta p).IsMonicOfDegree 2 := by
  unfold twoFaceRootAmplitudeRecoveredQuadratic
  dsimp only
  have hconst : (C (d.twoFaceRootAmplitudeGammaValue lam gamma p -
      d.twoFaceRootAmplitudeRecoveredSlope lam gamma beta p * lam gamma) :
        Polynomial ℝ).natDegree < 2 := by
    rw [natDegree_C]
    norm_num
  have hlinear : (C (d.twoFaceRootAmplitudeRecoveredSlope
      lam gamma beta p) * X : Polynomial ℝ).natDegree < 2 := by
    calc
      _ ≤ 1 := by
        simpa only [pow_one] using natDegree_C_mul_X_pow_le
          (d.twoFaceRootAmplitudeRecoveredSlope lam gamma beta p) 1
      _ < 2 := by norm_num
  exact (hK.add_right hconst).add_right hlinear

@[simp]
theorem twoFaceRootAmplitudeRecoveredQuadratic_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6) :
    d.twoFaceRootAmplitudeRecoveredQuadratic lam base gamma beta 0 =
      sixNodeExplicitRecoveredQuadratic lam base := by
  simp [twoFaceRootAmplitudeRecoveredQuadratic,
    twoFaceRootAmplitudeRecoveredSlope,
    twoFaceRootAmplitudeGammaValue, twoFaceRootAmplitudeBetaValue]

theorem twoFaceRootAmplitudeRecoveredQuadratic_eval_gamma
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hbaseGamma : base gamma = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource) :
    (d.twoFaceRootAmplitudeRecoveredQuadratic lam base gamma beta p).eval
        (lam gamma) =
      d.twoFaceRootAmplitudeGammaValue lam gamma p := by
  have hKgamma := explicitRecoveredQuadratic_eval_deleted_eq_zero
    hlam hbaseGamma hdet henergy
  simp [twoFaceRootAmplitudeRecoveredQuadratic, hKgamma]

theorem twoFaceRootAmplitudeRecoveredQuadratic_eval_beta
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource) :
    (d.twoFaceRootAmplitudeRecoveredQuadratic lam base gamma beta p).eval
        (lam beta) =
      d.twoFaceRootAmplitudeBetaValue lam beta p := by
  have hKbeta := explicitRecoveredQuadratic_eval_deleted_eq_zero
    hlam hbaseBeta hdet henergy
  have hgap : lam beta - lam gamma ≠ 0 :=
    sub_ne_zero.mpr (hlam.ne hgb).symm
  simp only [twoFaceRootAmplitudeRecoveredQuadratic, eval_add, eval_C,
    eval_mul, eval_X, hKbeta, zero_add]
  unfold twoFaceRootAmplitudeRecoveredSlope
  field_simp
  ring

theorem twoFaceRootAmplitudeGammaValue_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam : Fin 6 → ℝ) (gamma : Fin 6)
    (hden : d.twoFaceRootAmplitudeEndpointDenominator lam gamma 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (d.twoFaceRootAmplitudeGammaValue lam gamma) 0 := by
  exact (by fun_prop : ContDiffAt ℝ ⊤
      (fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦ p.2.1 ^ 2) 0).div
    (d.twoFaceRootAmplitudeEndpointDenominator_contDiffAt lam gamma) hden

theorem twoFaceRootAmplitudeBetaValue_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam : Fin 6 → ℝ) (beta : Fin 6)
    (hden : d.twoFaceRootAmplitudeEndpointDenominator lam beta 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (d.twoFaceRootAmplitudeBetaValue lam beta) 0 := by
  exact (by fun_prop : ContDiffAt ℝ ⊤
      (fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦ p.2.2 ^ 2) 0).div
    (d.twoFaceRootAmplitudeEndpointDenominator_contDiffAt lam beta) hden

theorem twoFaceRootAmplitudeRecoveredSlope_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6)
    (hdenGamma :
      d.twoFaceRootAmplitudeEndpointDenominator lam gamma 0 ≠ 0)
    (hdenBeta :
      d.twoFaceRootAmplitudeEndpointDenominator lam beta 0 ≠ 0) :
    ContDiffAt ℝ ⊤
      (d.twoFaceRootAmplitudeRecoveredSlope lam gamma beta) 0 := by
  unfold twoFaceRootAmplitudeRecoveredSlope
  exact ((d.twoFaceRootAmplitudeBetaValue_contDiffAt
      lam beta hdenBeta).sub
    (d.twoFaceRootAmplitudeGammaValue_contDiffAt
      lam gamma hdenGamma)).div_const _

theorem twoFaceRootAmplitudeRecoveredQuadratic_eval_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6)
    (hdenGamma :
      d.twoFaceRootAmplitudeEndpointDenominator lam gamma 0 ≠ 0)
    (hdenBeta :
      d.twoFaceRootAmplitudeEndpointDenominator lam beta 0 ≠ 0)
    (x : ℝ) :
    ContDiffAt ℝ ⊤ (fun p ↦
      (d.twoFaceRootAmplitudeRecoveredQuadratic
        lam base gamma beta p).eval x) 0 := by
  unfold twoFaceRootAmplitudeRecoveredQuadratic
  dsimp only
  simp only [eval_add, eval_C, eval_mul, eval_X]
  exact (contDiffAt_const.add
    ((d.twoFaceRootAmplitudeGammaValue_contDiffAt
      lam gamma hdenGamma).sub
      ((d.twoFaceRootAmplitudeRecoveredSlope_contDiffAt
        lam gamma beta hdenGamma hdenBeta).mul contDiffAt_const))).add
    ((d.twoFaceRootAmplitudeRecoveredSlope_contDiffAt
      lam gamma beta hdenGamma hdenBeta).mul contDiffAt_const)

theorem twoFaceRootAmplitudeFixedFactorWeight_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6)
    (hdenGamma :
      d.twoFaceRootAmplitudeEndpointDenominator lam gamma 0 ≠ 0)
    (hdenBeta :
      d.twoFaceRootAmplitudeEndpointDenominator lam beta 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (d.twoFaceRootAmplitudeFixedFactorWeight
      lam base gamma beta) 0 := by
  rw [contDiffAt_pi]
  intro i
  change ContDiffAt ℝ ⊤ (fun p ↦
    sixNodeNodalWeight lam i *
      (d.twoFaceRootAmplitudeRecoveredQuadratic
        lam base gamma beta p).eval (lam i) *
      (d.oppositeCubic p.1).eval (lam i)) 0
  exact (contDiffAt_const.mul
      (d.twoFaceRootAmplitudeRecoveredQuadratic_eval_contDiffAt
        lam base gamma beta hdenGamma hdenBeta (lam i))).mul
    ((d.oppositeCubic_eval_contDiffAt_twoFace (lam i)).comp
      (f := fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦ p.1) 0
      (by fun_prop))

theorem twoFaceRootAmplitudeFixedFactorWeightSwap_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6)
    (hdenGamma :
      d.twoFaceRootAmplitudeEndpointDenominator lam gamma 0 ≠ 0)
    (hdenBeta :
      d.twoFaceRootAmplitudeEndpointDenominator lam beta 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (d.twoFaceRootAmplitudeFixedFactorWeightSwap
      lam base gamma beta) 0 := by
  rw [contDiffAt_pi]
  intro i
  change ContDiffAt ℝ ⊤ (fun p ↦
    sixNodeNodalWeight lam i *
      (d.twoFaceRootAmplitudeRecoveredQuadratic
        lam base gamma beta p).eval (lam i) *
      (d.positiveCubic p.1).eval (lam i)) 0
  exact (contDiffAt_const.mul
      (d.twoFaceRootAmplitudeRecoveredQuadratic_eval_contDiffAt
        lam base gamma beta hdenGamma hdenBeta (lam i))).mul
    ((d.positiveCubic_eval_contDiffAt_twoFace (lam i)).comp
      (f := fun p : SixNodeTwoFaceCubicGcdRootAmplitudeSource ↦ p.1) 0
      (by fun_prop))

theorem sum_twoFaceRootAmplitudeFixedFactorWeight
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam)
    (hK : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2)
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource) :
    ∑ i : Fin 6, d.twoFaceRootAmplitudeFixedFactorWeight
      lam base gamma beta p i = 1 :=
  sum_sixNodeFixedFactorWeight_eq_one hlam
    (d.twoFaceRootAmplitudeRecoveredQuadratic_isMonicOfDegree hK p)
    (d.oppositeCubic_isMonicOfDegree p.1)

theorem twoFaceRootAmplitudeFixedFactorWeight_gamma
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hbaseGamma : base gamma = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource)
    (hden : d.twoFaceRootAmplitudeEndpointDenominator
      lam gamma p ≠ 0) :
    d.twoFaceRootAmplitudeFixedFactorWeight
      lam base gamma beta p gamma = p.2.1 ^ 2 := by
  unfold twoFaceRootAmplitudeFixedFactorWeight sixNodeFixedFactorWeight
  rw [d.twoFaceRootAmplitudeRecoveredQuadratic_eval_gamma
    hlam hbaseGamma hdet henergy]
  unfold twoFaceRootAmplitudeGammaValue
  unfold twoFaceRootAmplitudeEndpointDenominator at hden ⊢
  have hcancel := mul_div_cancel_right₀ (p.2.1 ^ 2) hden
  convert hcancel using 1 <;> ring

theorem twoFaceRootAmplitudeFixedFactorWeight_beta
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (p : SixNodeTwoFaceCubicGcdRootAmplitudeSource)
    (hden : d.twoFaceRootAmplitudeEndpointDenominator
      lam beta p ≠ 0) :
    d.twoFaceRootAmplitudeFixedFactorWeight
      lam base gamma beta p beta = p.2.2 ^ 2 := by
  unfold twoFaceRootAmplitudeFixedFactorWeight sixNodeFixedFactorWeight
  rw [d.twoFaceRootAmplitudeRecoveredQuadratic_eval_beta
    hlam hgb hbaseBeta hdet henergy]
  unfold twoFaceRootAmplitudeBetaValue
  unfold twoFaceRootAmplitudeEndpointDenominator at hden ⊢
  have hcancel := mul_div_cancel_right₀ (p.2.2 ^ 2) hden
  convert hcancel using 1 <;> ring

/-- Any smooth fixed-product allocation through the two-face collision is
represented by the signed root/amplitude chart and has
zero factor normal. -/
theorem eventually_twoFaceRootAmplitudeChart_factorNormal_zero_along_fixedProduct
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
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
    (e : E → SixNodeTwoFaceCubicGcdRootAmplitudeSource)
    (level : E → ℝ)
    (he : ContDiffAt ℝ ⊤ e 0) (he0 : e 0 = 0)
    (hlevel : ContinuousAt level 0) (hlevel0 : level 0 = 0)
    (hproduct : ∀ᶠ x in nhds 0,
      d.positiveCubic (e x).1 * d.oppositeCubic (e x).1 =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base - level x ^ 2)) :
    ∀ᶠ x in nhds 0,
      sixNodeExplicitFactorNormal lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (d.twoFaceRootAmplitudeChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
              hfixed (e x))) = 0 := by
  let K : SixNodeTwoFaceCubicGcdRootAmplitudeSource → Polynomial ℝ :=
    d.twoFaceRootAmplitudeRecoveredQuadratic lam base gamma beta
  let W₀ : SixNodeTwoFaceCubicGcdRootAmplitudeSource → Fin 6 → ℝ :=
    d.twoFaceRootAmplitudeFixedFactorWeight lam base gamma beta
  let W₁ : SixNodeTwoFaceCubicGcdRootAmplitudeSource → Fin 6 → ℝ :=
    d.twoFaceRootAmplitudeFixedFactorWeightSwap lam base gamma beta
  let W : E → Fin 6 → ℝ := fun x ↦ W₀ (e x)
  let W₁e : E → Fin 6 → ℝ := fun x ↦ W₁ (e x)
  have hKmono :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hdenGamma₀ := d.twoFaceRootAmplitudeEndpointDenominator_zero_ne
    (i := gamma) hlam henergy hfixed hQzero
  have hdenBeta₀ := d.twoFaceRootAmplitudeEndpointDenominator_zero_ne
    (i := beta) hlam henergy hfixed hQzero
  have hW₀diff := d.twoFaceRootAmplitudeFixedFactorWeight_contDiffAt
    lam base gamma beta hdenGamma₀ hdenBeta₀
  have hW₁diff := d.twoFaceRootAmplitudeFixedFactorWeightSwap_contDiffAt
    lam base gamma beta hdenGamma₀ hdenBeta₀
  have hWdiff : ContDiffAt ℝ ⊤ W 0 := by
    change ContDiffAt ℝ ⊤
      (d.twoFaceRootAmplitudeFixedFactorWeight
        lam base gamma beta ∘ e) 0
    have hout : ContDiffAt ℝ ⊤
        (d.twoFaceRootAmplitudeFixedFactorWeight lam base gamma beta)
          (e 0) := by
      rw [he0]
      exact hW₀diff
    exact hout.comp (f := e) 0 he
  have hW₁ediff : ContDiffAt ℝ ⊤ W₁e 0 := by
    change ContDiffAt ℝ ⊤
      (d.twoFaceRootAmplitudeFixedFactorWeightSwap
        lam base gamma beta ∘ e) 0
    have hout : ContDiffAt ℝ ⊤
        (d.twoFaceRootAmplitudeFixedFactorWeightSwap lam base gamma beta)
          (e 0) := by
      rw [he0]
      exact hW₁diff
    exact hout.comp (f := e) 0 he
  have hW₀zero : W₀ 0 = base := by
    change sixNodeFixedFactorWeight lam
      (d.twoFaceRootAmplitudeRecoveredQuadratic
        lam base gamma beta 0)
      (d.oppositeCubic (0 : Fin 3 → ℝ)) = base
    rw [d.twoFaceRootAmplitudeRecoveredQuadratic_zero, hQzero]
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
    rw [← d.twoFaceRootAmplitudeRecoveredQuadratic_zero
      lam base gamma beta]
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
        (d.twoFaceRootAmplitudeRecoveredQuadratic
          lam base gamma beta 0)
        (d.oppositeCubic (0 : Fin 3 → ℝ))) =
      sixNodeFixedFactorWeight lam
        (d.twoFaceRootAmplitudeRecoveredQuadratic
          lam base gamma beta 0)
        (d.positiveCubic (0 : Fin 3 → ℝ))
    rw [d.twoFaceRootAmplitudeRecoveredQuadratic_zero]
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
  have hdenGammaEvent : ∀ᶠ x in nhds 0,
      d.twoFaceRootAmplitudeEndpointDenominator lam gamma (e x) ≠ 0 := by
    have hnear : ∀ᶠ p in nhds 0,
        d.twoFaceRootAmplitudeEndpointDenominator lam gamma p ≠ 0 :=
      (d.twoFaceRootAmplitudeEndpointDenominator_contDiffAt
        lam gamma).continuousAt.tendsto
          |>.eventually (eventually_ne_nhds hdenGamma₀)
    exact heT.eventually hnear
  have hdenBetaEvent : ∀ᶠ x in nhds 0,
      d.twoFaceRootAmplitudeEndpointDenominator lam beta (e x) ≠ 0 := by
    have hnear : ∀ᶠ p in nhds 0,
        d.twoFaceRootAmplitudeEndpointDenominator lam beta p ≠ 0 :=
      (d.twoFaceRootAmplitudeEndpointDenominator_contDiffAt
        lam beta).continuousAt.tendsto
          |>.eventually (eventually_ne_nhds hdenBeta₀)
    exact heT.eventually hnear
  have hsumW (x : E) : ∑ i : Fin 6, W x i = 1 :=
    d.sum_twoFaceRootAmplitudeFixedFactorWeight hlam hKmono (e x)
  let z : E → SixNodeSignedEndpointWeightChartSpace gamma beta := fun x ↦
    (sixNodeSignedEndpointRetainedOfWeight base gamma beta pivot
      hbaseGamma hbaseBeta hgb hgp hbp hsum (W x) (hsumW x), (e x).2)
  have hzT : Tendsto z (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have hret : Tendsto
        (fun x ↦ sixNodeSignedEndpointRetainedOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hsum (W x) (hsumW x))
        (nhds 0)
        (nhds (0 : sixNodeSignedEndpointRetainedTangent gamma beta)) := by
      rw [tendsto_subtype_rng]
      change Tendsto
        (fun x ↦ sixNodeSignedEndpointRetainedRaw
          base gamma beta pivot (W x))
        (nhds 0) (nhds (0 : Fin 6 → ℝ))
      have ht := (continuous_sixNodeSignedEndpointRetainedRaw
        base gamma beta pivot).continuousAt.tendsto.comp
          hWdiff.continuousAt.tendsto
      rw [hWzero,
        sixNodeSignedEndpointRetainedRaw_self hbaseGamma hbaseBeta] at ht
      exact ht
    have hamp : Tendsto (fun x ↦ (e x).2) (nhds 0)
        (nhds (0 : ℝ × ℝ)) := by
      change Tendsto (Prod.snd ∘ e) (nhds 0) (nhds (0 : ℝ × ℝ))
      exact continuousAt_snd.tendsto.comp heT
    change Tendsto
      (fun x ↦ (sixNodeSignedEndpointRetainedOfWeight
        base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
          hsum (W x) (hsumW x), (e x).2))
      (nhds 0) (nhds ((0, (0, 0)) :
        SixNodeSignedEndpointWeightChartSpace gamma beta))
    exact hret.prodMk_nhds hamp
  have hleft := eventually_sixNodeTwoFacePSignedCoordinateInverse_map
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hleftAlong := hzT.eventually hleft
  filter_upwards [hdenGammaEvent, hdenBetaEvent, hdetEvent,
    hdetSwapEvent, henergyEvent, hproduct, hleftAlong] with
      x hdenGammax hdenBetax hdetx hdetSwapx hCx hproductx hleftx
  let P := d.positiveCubic (e x).1
  let Q := d.oppositeCubic (e x).1
  have hKx := d.twoFaceRootAmplitudeRecoveredQuadratic_isMonicOfDegree
    (gamma := gamma) (beta := beta) hKmono (e x)
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (d.positiveCubic_isMonicOfDegree (e x).1)
      (d.oppositeCubic_isMonicOfDegree (e x).1)
      hKx hCx hproductx
      (by simpa only [W, W₀,
        twoFaceRootAmplitudeFixedFactorWeight] using hdetx)
      (by simpa only [W₁e, W₁,
        twoFaceRootAmplitudeFixedFactorWeightSwap] using hdetSwapx)
  rcases hactual with ⟨_hmass, _hmassSwap, hcanonical, _hcanonicalSwap,
    _henergyW, _henergySwap, _hmap, hKactual, _hKactualSwap, hnormal⟩
  have hgamma : W x gamma = (e x).2.1 ^ 2 := by
    simpa only [W, W₀] using
      d.twoFaceRootAmplitudeFixedFactorWeight_gamma
        hlam hbaseGamma hdet henergy (e x) hdenGammax
  have hbeta : W x beta = (e x).2.2 ^ 2 := by
    simpa only [W, W₀] using
      d.twoFaceRootAmplitudeFixedFactorWeight_beta
        hlam hgb hbaseBeta hdet henergy (e x) hdenBetax
  have hchartW :
      sixNodeSignedEndpointWeight base gamma beta pivot (z x) = W x := by
    change base + sixNodeSignedEndpointRetainedRaw
        base gamma beta pivot (W x) +
      Pi.single gamma ((e x).2.1 ^ 2) +
      Pi.single beta ((e x).2.2 ^ 2) -
        Pi.single pivot ((e x).2.1 ^ 2 + (e x).2.2 ^ 2) = W x
    rw [← hgamma, ← hbeta]
    unfold sixNodeSignedEndpointRetainedRaw
    abel
  have hcanonicalW : sixNodeCanonicalCubic lam (W x) =
      d.positiveCubic (e x).1 := by
    simpa only [W, W₀,
      twoFaceRootAmplitudeFixedFactorWeight] using hcanonical
  have hKactualW : sixNodeExplicitRecoveredQuadratic lam (W x) =
      d.twoFaceRootAmplitudeRecoveredQuadratic
        lam base gamma beta (e x) := by
    simpa only [W, W₀,
      twoFaceRootAmplitudeFixedFactorWeight] using hKactual
  have hnormalW : sixNodeExplicitFactorNormal lam (W x) = 0 := by
    simpa only [W, W₀,
      twoFaceRootAmplitudeFixedFactorWeight] using hnormal
  have hcoord : sixNodeTwoFacePSignedCoordinateMap
      lam base gamma beta pivot (z x) =
        d.twoFaceRootAmplitudeStateMap (e x) := by
    apply Prod.ext
    · funext j
      change
        (sixNodeCanonicalCubic lam
            (sixNodeSignedEndpointWeight base gamma beta pivot (z x))).coeff
              (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ) =
          (d.positiveCubic (e x).1).coeff (j : ℕ) -
            (d.positiveCubic 0).coeff (j : ℕ)
      rw [hchartW, hcanonicalW, hPzero]
    · rfl
  have hchartEq : d.twoFaceRootAmplitudeChart
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
        (e x) = z x := by
    rw [twoFaceRootAmplitudeChart, ← hcoord]
    exact hleftx
  rw [hchartEq, hchartW]
  exact hnormalW

private theorem eventually_twoFaceFourLine_factorNormal_zero_of_fixedProduct
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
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
          (sixNodeTwoFaceCubicGcdFourLineToRootAmplitude (insert kt)).1 *
        d.oppositeCubic
          (sixNodeTwoFaceCubicGcdFourLineToRootAmplitude (insert kt)).1 =
      sixNodeNodalPolynomial lam +
        C (threeStepWeightEnergy lam base - kt.2 ^ 2)) :
    ∀ᶠ kt in nhds 0,
      sixNodeExplicitFactorNormal lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (insert kt))) = 0 := by
  have he : ContDiffAt ℝ ⊤
      (fun kt ↦ sixNodeTwoFaceCubicGcdFourLineToRootAmplitude
        (insert kt)) 0 :=
    sixNodeTwoFaceCubicGcdFourLineRootAmplitudeLinearEquiv.contDiff.contDiffAt.comp
      (f := insert) 0 hinsert
  have he0 : sixNodeTwoFaceCubicGcdFourLineToRootAmplitude (insert 0) = 0 := by
    rw [hinsert0, sixNodeTwoFaceCubicGcdFourLineToRootAmplitude_zero]
  have hout :=
    d.eventually_twoFaceRootAmplitudeChart_factorNormal_zero_along_fixedProduct
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        hfixed hPzero hQzero
        (fun kt ↦ sixNodeTwoFaceCubicGcdFourLineToRootAmplitude
          (insert kt)) (fun kt ↦ kt.2) he he0 continuousAt_snd rfl hproduct
  simpa only [twoFaceFourLineChart] using hout

private theorem oppositeCubic_zero_eq_twoFace_canonicalSwap_of_selfDual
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

/-- Zero factor normal on the `a=0,d=0` two-face allocation line. -/
theorem eventually_twoFaceFourLineAC_factorNormal_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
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
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (((kt.1, kt.2), 0), kt.2))) = 0 := by
  have hQzero := d.oppositeCubic_zero_eq_twoFace_canonicalSwap_of_selfDual
    hPzero hself
  apply d.eventually_twoFaceFourLine_factorNormal_zero_of_fixedProduct
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hQzero (fun kt ↦ (((kt.1, kt.2), 0), kt.2))
  · fun_prop
  · ext <;> simp
  · filter_upwards [d.eventually_fourLineAC_fixedProduct] with kt hkt
    simpa [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude,
      sixNodeCubicGcdFourLineToRootK] using hkt

/-- Zero factor normal on the `a=0,c=0` two-face allocation line. -/
theorem eventually_twoFaceFourLineAD_factorNormal_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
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
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (((kt.1, 0), kt.2), kt.2))) = 0 := by
  have hQzero := d.oppositeCubic_zero_eq_twoFace_canonicalSwap_of_selfDual
    hPzero hself
  apply d.eventually_twoFaceFourLine_factorNormal_zero_of_fixedProduct
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hQzero (fun kt ↦ (((kt.1, 0), kt.2), kt.2))
  · fun_prop
  · ext <;> simp
  · filter_upwards [d.eventually_fourLineAD_fixedProduct] with kt hkt
    simpa [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude,
      sixNodeCubicGcdFourLineToRootK] using hkt

/-- Zero factor normal on the `b=0,c=0` two-face allocation line. -/
theorem eventually_twoFaceFourLineBD_factorNormal_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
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
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (((kt.1, 0), kt.2), 0))) = 0 := by
  have hQzero := d.oppositeCubic_zero_eq_twoFace_canonicalSwap_of_selfDual
    hPzero hself
  apply d.eventually_twoFaceFourLine_factorNormal_zero_of_fixedProduct
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hQzero (fun kt ↦ (((kt.1, 0), kt.2), 0))
  · fun_prop
  · ext <;> simp
  · filter_upwards [d.eventually_fourLineBD_fixedProduct] with kt hkt
    simpa [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude,
      sixNodeCubicGcdFourLineToRootK] using hkt

/-- Zero factor normal on the `b=0,d=0` two-face allocation line. -/
theorem eventually_twoFaceFourLineBC_factorNormal_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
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
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (((kt.1, kt.2), 0), 0))) = 0 := by
  have hQzero := d.oppositeCubic_zero_eq_twoFace_canonicalSwap_of_selfDual
    hPzero hself
  apply d.eventually_twoFaceFourLine_factorNormal_zero_of_fixedProduct
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hQzero (fun kt ↦ (((kt.1, kt.2), 0), 0))
  · fun_prop
  · ext <;> simp
  · filter_upwards [d.eventually_fourLineBC_fixedProduct] with kt hkt
    simpa [sixNodeTwoFaceCubicGcdFourLineToRootAmplitude,
      sixNodeCubicGcdFourLineToRootK] using hkt

/-! ## Consequent vanishing of both current moving-root normals -/

/-- A zero affine factor-normal polynomial annihilates both of its current
moving-root evaluations. This keeps the conclusion in the
signed endpoint chart used by the two-face completion. -/
theorem eventually_twoFace_currentMovingNormals_zero_of_factorNormal
    {E : Type*} {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {p : E → SixNodeSignedEndpointWeightChartSpace gamma beta}
    {l : Filter E}
    (hnormal : ∀ᶠ x in l,
      sixNodeExplicitFactorNormal lam
        (sixNodeSignedEndpointWeight base gamma beta pivot (p x)) = 0) :
    ∀ᶠ x in l,
      sixNodeSignedEndpointCurrentLowerMovingNormal
          lam base gamma beta pivot (p x) = 0 ∧
        sixNodeSignedEndpointCurrentUpperMovingNormal
          lam base gamma beta pivot (p x) = 0 := by
  filter_upwards [hnormal] with x hx
  constructor <;>
    simp [sixNodeSignedEndpointCurrentLowerMovingNormal,
      sixNodeSignedEndpointCurrentUpperMovingNormal, hx]

section CurrentMovingNormalFourLines

variable {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
variable
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)

include hdetNext hPzero hself

/-- Both current moving-root normals vanish on the `a=0,d=0` line. -/
theorem eventually_twoFaceFourLineAC_currentMovingNormals_zero :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      sixNodeSignedEndpointCurrentLowerMovingNormal
          lam base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (((kt.1, kt.2), 0), kt.2)) = 0 ∧
        sixNodeSignedEndpointCurrentUpperMovingNormal
          lam base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (((kt.1, kt.2), 0), kt.2)) = 0 := by
  apply eventually_twoFace_currentMovingNormals_zero_of_factorNormal
  exact d.eventually_twoFaceFourLineAC_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself

/-- Both current moving-root normals vanish on the `a=0,c=0` line. -/
theorem eventually_twoFaceFourLineAD_currentMovingNormals_zero :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      sixNodeSignedEndpointCurrentLowerMovingNormal
          lam base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (((kt.1, 0), kt.2), kt.2)) = 0 ∧
        sixNodeSignedEndpointCurrentUpperMovingNormal
          lam base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (((kt.1, 0), kt.2), kt.2)) = 0 := by
  apply eventually_twoFace_currentMovingNormals_zero_of_factorNormal
  exact d.eventually_twoFaceFourLineAD_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself

/-- Both current moving-root normals vanish on the `b=0,c=0` line. -/
theorem eventually_twoFaceFourLineBD_currentMovingNormals_zero :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      sixNodeSignedEndpointCurrentLowerMovingNormal
          lam base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (((kt.1, 0), kt.2), 0)) = 0 ∧
        sixNodeSignedEndpointCurrentUpperMovingNormal
          lam base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (((kt.1, 0), kt.2), 0)) = 0 := by
  apply eventually_twoFace_currentMovingNormals_zero_of_factorNormal
  exact d.eventually_twoFaceFourLineBD_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself

/-- Both current moving-root normals vanish on the `b=0,d=0` line. -/
theorem eventually_twoFaceFourLineBC_currentMovingNormals_zero :
    ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      sixNodeSignedEndpointCurrentLowerMovingNormal
          lam base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (((kt.1, kt.2), 0), 0)) = 0 ∧
        sixNodeSignedEndpointCurrentUpperMovingNormal
          lam base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (((kt.1, kt.2), 0), 0)) = 0 := by
  apply eventually_twoFace_currentMovingNormals_zero_of_factorNormal
  exact d.eventually_twoFaceFourLineBC_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself

end CurrentMovingNormalFourLines

end SixNodeCubicGcdSplitRootData

end

end ProofProject
