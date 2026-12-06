module

public import ProofProject.SixNodePositiveCubicGcdGeneratorChange
public import ProofProject.SixNodeCubicGcdQuadraticObstruction
public import ProofProject.PairSquareCoefficientAtBase

@[expose] public section


/-!
# Reading the cubic-gcd coefficient determinant from two scalar curves

The primary line `(c,d,b)=(0,0,t)` and the opposite line
`(c,d,b)=(t,t,0)` kill one complete-intersection generator and make the
other exactly `t^2`.  Thus the four entries of any continuous division
matrix are intrinsic half-second derivatives of the two current normals.
This file connects those four derivatives to the finite interpolation
determinant.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology Interval

set_option maxHeartbeats 4000000

/-- A continuous scalar square quotient is its half-second derivative at
the origin. -/
theorem continuous_sq_quotient_zero_eq_half_iteratedDeriv
    {f q : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hq : ContinuousAt q 0)
    (hfactor : ∀ᶠ t in nhds (0 : ℝ), f t = t ^ 2 * q t) :
    q 0 = (2 : ℝ)⁻¹ * iteratedDeriv 2 f 0 := by
  have hfun : f =ᶠ[nhds (0 : ℝ)] (fun t ↦ t ^ 2 * q t) := hfactor
  have hf0 : f 0 = 0 := by
    rw [hfun.self_of_nhds]
    simp
  have hmodel : HasDerivAt (fun t : ℝ ↦ t ^ 2 * q t) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto (fun t : ℝ ↦ t * q t)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hid : Tendsto (fun t : ℝ ↦ t) (nhds (0 : ℝ)) (nhds 0) :=
        tendsto_id
      have hmul := hid.mul hq.tendsto
      have hle : (𝓝[≠] (0 : ℝ)) ≤ nhds 0 := nhdsWithin_le_nhds
      have hmul' := hmul.mono_left hle
      simpa using hmul'
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have htne : t ≠ 0 := by simpa using ht0
    simp [htne]
    field_simp
  have hfDeriv : fderiv ℝ f 0 (1 : ℝ) = 0 := by
    have hmodelF : fderiv ℝ (fun t : ℝ ↦ t ^ 2 * q t) 0 = 0 := by
      simpa using hmodel.hasFDerivAt.fderiv
    rw [hfun.fderiv_eq, hmodelF]
    simp
  have hcoefficient :
      q 0 = secondOrderHadamardCoefficient f 0 1 0 := by
    apply sq_factor_coefficient_at_base
      (normal := fun t : ℝ ↦ t) (f := f) (q := q)
      (x₀ := 0) (v := 1)
    · fun_prop
    · rfl
    · simp
    · exact hf
    · exact hf0
    · exact hfDeriv
    · exact hq
    · simpa using hfactor
  rw [hcoefficient]
  unfold secondOrderHadamardCoefficient
  simp only [smul_eq_mul, zero_mul, mul_zero, add_zero]
  rw [intervalIntegral.integral_mul_const]
  have hint : (∫ x : ℝ in 0..1, (1 - x)) = 1 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x - x ^ 2 / 2)]
    · norm_num
    · intro x hx
      convert (hasDerivAt_id' (x := x)).sub
        ((hasDerivAt_pow 2 x).div_const 2) using 1
      norm_num
    · exact (continuous_const.sub continuous_id).intervalIntegrable 0 1
  rw [hint, iteratedDeriv_eq_iteratedFDeriv]
  ring

/-- The source direction on which the primary generator is `t^2`. -/
def sixNodePositiveCubicGcdPrimaryProbeDirection :
    SixNodeCubicGcdFourLineSource :=
  (((0, 0), 0), 1)

/-- The source direction on which the opposite generator is `t^2`. -/
def sixNodePositiveCubicGcdOppositeProbeDirection :
    SixNodeCubicGcdFourLineSource :=
  (((0, 1), 1), 0)

@[simp]
theorem sixNodePositiveCubicGcd_primaryProbe_generators (t : ℝ) :
    sixNodePositiveCubicGcdFourLinePrimaryGenerator
          (t • sixNodePositiveCubicGcdPrimaryProbeDirection) = t ^ 2 ∧
      sixNodePositiveCubicGcdFourLineOppositeGenerator
          (t • sixNodePositiveCubicGcdPrimaryProbeDirection) = 0 := by
  simp [sixNodePositiveCubicGcdPrimaryProbeDirection,
    sixNodePositiveCubicGcdFourLinePrimaryGenerator,
    sixNodePositiveCubicGcdFourLineOppositeGenerator]
  ring

@[simp]
theorem sixNodePositiveCubicGcd_oppositeProbe_generators (t : ℝ) :
    sixNodePositiveCubicGcdFourLinePrimaryGenerator
          (t • sixNodePositiveCubicGcdOppositeProbeDirection) = 0 ∧
      sixNodePositiveCubicGcdFourLineOppositeGenerator
          (t • sixNodePositiveCubicGcdOppositeProbeDirection) = t ^ 2 := by
  simp [sixNodePositiveCubicGcdOppositeProbeDirection,
    sixNodePositiveCubicGcdFourLinePrimaryGenerator,
    sixNodePositiveCubicGcdFourLineOppositeGenerator]
  ring

namespace SixNodeCubicGcdSplitRootData
namespace PositiveFourLineCurrentNormalCoefficientData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}
variable {lam base : Fin 6 → ℝ}
variable {hlam : Function.Injective lam} {hbasePos : ∀ i, 0 < base i}
variable {hbaseSum : ∑ i : Fin 6, base i = 1}
variable {hbaseFixed : sixNodeCanonicalCubic lam base *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
    sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
variable {d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂}

private theorem probe_tendsto (v : SixNodeCubicGcdFourLineSource) :
    Tendsto (fun t : ℝ ↦ t • v) (nhds 0) (nhds 0) := by
  have h : ContinuousAt (fun t : ℝ ↦ t • v) 0 := by fun_prop
  simpa using h.tendsto

/-- The primary lower matrix entry is the intrinsic half-second derivative
of the lower current normal on the primary probe. -/
theorem lowerPrimary_eq_half_iteratedDeriv
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    coeff.lowerPrimary 0 = (2 : ℝ)⁻¹ * iteratedDeriv 2
      (fun t : ℝ ↦ d.positiveFourLineCurrentLowerNormal
        lam base hlam hbasePos hbaseSum hbaseFixed
          (t • sixNodePositiveCubicGcdPrimaryProbeDirection)) 0 := by
  let f : ℝ → ℝ := fun t ↦ d.positiveFourLineCurrentLowerNormal
    lam base hlam hbasePos hbaseSum hbaseFixed
      (t • sixNodePositiveCubicGcdPrimaryProbeDirection)
  let q : ℝ → ℝ := fun t ↦
    coeff.lowerPrimary
      (t • sixNodePositiveCubicGcdPrimaryProbeDirection)
  have hf : ContDiffAt ℝ 2 f 0 := by
    have hout := d.positiveFourLineCurrentLowerNormal_contDiffAt_six
      hlam hbasePos hbaseSum hbaseFixed hK hrs
    have hline : ContDiffAt ℝ 2
        (fun t : ℝ ↦ t • sixNodePositiveCubicGcdPrimaryProbeDirection) 0 := by
      fun_prop
    have houtTwo : ContDiffAt ℝ 2
        (d.positiveFourLineCurrentLowerNormal
          lam base hlam hbasePos hbaseSum hbaseFixed) 0 :=
      hout.of_le (by norm_num)
    have hlineZero :
        (0 : ℝ) • sixNodePositiveCubicGcdPrimaryProbeDirection = 0 := by simp
    have houtAt : ContDiffAt ℝ 2
        (d.positiveFourLineCurrentLowerNormal
          lam base hlam hbasePos hbaseSum hbaseFixed)
        ((0 : ℝ) • sixNodePositiveCubicGcdPrimaryProbeDirection) := by
      rw [hlineZero]
      exact houtTwo
    have hcomp := houtAt.comp 0 hline
    simpa only [f, Function.comp_def] using hcomp
  have hq : ContinuousAt q 0 := by
    have hline : ContinuousAt
        (fun t : ℝ ↦ t • sixNodePositiveCubicGcdPrimaryProbeDirection) 0 := by
      fun_prop
    have hcomp := coeff.lowerPrimary_continuousAt.comp_of_eq hline (by simp)
    simpa only [q, Function.comp_def] using hcomp
  have hfactor : ∀ᶠ t in nhds (0 : ℝ), f t = t ^ 2 * q t := by
    have heq := (probe_tendsto
      sixNodePositiveCubicGcdPrimaryProbeDirection).eventually coeff.lower_eq
    filter_upwards [heq] with t ht
    simpa [f, q] using ht
  simpa [f, q] using continuous_sq_quotient_zero_eq_half_iteratedDeriv
    hf hq hfactor

theorem upperPrimary_eq_half_iteratedDeriv
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    coeff.upperPrimary 0 = (2 : ℝ)⁻¹ * iteratedDeriv 2
      (fun t : ℝ ↦ d.positiveFourLineCurrentUpperNormal
        lam base hlam hbasePos hbaseSum hbaseFixed
          (t • sixNodePositiveCubicGcdPrimaryProbeDirection)) 0 := by
  let f : ℝ → ℝ := fun t ↦ d.positiveFourLineCurrentUpperNormal
    lam base hlam hbasePos hbaseSum hbaseFixed
      (t • sixNodePositiveCubicGcdPrimaryProbeDirection)
  let q : ℝ → ℝ := fun t ↦
    coeff.upperPrimary
      (t • sixNodePositiveCubicGcdPrimaryProbeDirection)
  have hf : ContDiffAt ℝ 2 f 0 := by
    have hout := d.positiveFourLineCurrentUpperNormal_contDiffAt_six
      hlam hbasePos hbaseSum hbaseFixed hK hrs
    have hline : ContDiffAt ℝ 2
        (fun t : ℝ ↦ t • sixNodePositiveCubicGcdPrimaryProbeDirection) 0 := by
      fun_prop
    have houtTwo : ContDiffAt ℝ 2
        (d.positiveFourLineCurrentUpperNormal
          lam base hlam hbasePos hbaseSum hbaseFixed) 0 :=
      hout.of_le (by norm_num)
    have hlineZero :
        (0 : ℝ) • sixNodePositiveCubicGcdPrimaryProbeDirection = 0 := by simp
    have houtAt : ContDiffAt ℝ 2
        (d.positiveFourLineCurrentUpperNormal
          lam base hlam hbasePos hbaseSum hbaseFixed)
        ((0 : ℝ) • sixNodePositiveCubicGcdPrimaryProbeDirection) := by
      rw [hlineZero]
      exact houtTwo
    have hcomp := houtAt.comp 0 hline
    simpa only [f, Function.comp_def] using hcomp
  have hq : ContinuousAt q 0 := by
    have hline : ContinuousAt
        (fun t : ℝ ↦ t • sixNodePositiveCubicGcdPrimaryProbeDirection) 0 := by
      fun_prop
    have hcomp := coeff.upperPrimary_continuousAt.comp_of_eq hline (by simp)
    simpa only [q, Function.comp_def] using hcomp
  have hfactor : ∀ᶠ t in nhds (0 : ℝ), f t = t ^ 2 * q t := by
    have heq := (probe_tendsto
      sixNodePositiveCubicGcdPrimaryProbeDirection).eventually coeff.upper_eq
    filter_upwards [heq] with t ht
    simpa [f, q] using ht
  simpa [f, q] using continuous_sq_quotient_zero_eq_half_iteratedDeriv
    hf hq hfactor

theorem lowerOpposite_eq_half_iteratedDeriv
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    coeff.lowerOpposite 0 = (2 : ℝ)⁻¹ * iteratedDeriv 2
      (fun t : ℝ ↦ d.positiveFourLineCurrentLowerNormal
        lam base hlam hbasePos hbaseSum hbaseFixed
          (t • sixNodePositiveCubicGcdOppositeProbeDirection)) 0 := by
  let f : ℝ → ℝ := fun t ↦ d.positiveFourLineCurrentLowerNormal
    lam base hlam hbasePos hbaseSum hbaseFixed
      (t • sixNodePositiveCubicGcdOppositeProbeDirection)
  let q : ℝ → ℝ := fun t ↦
    coeff.lowerOpposite
      (t • sixNodePositiveCubicGcdOppositeProbeDirection)
  have hf : ContDiffAt ℝ 2 f 0 := by
    have hout := d.positiveFourLineCurrentLowerNormal_contDiffAt_six
      hlam hbasePos hbaseSum hbaseFixed hK hrs
    have hline : ContDiffAt ℝ 2
        (fun t : ℝ ↦ t • sixNodePositiveCubicGcdOppositeProbeDirection) 0 := by
      fun_prop
    have houtTwo : ContDiffAt ℝ 2
        (d.positiveFourLineCurrentLowerNormal
          lam base hlam hbasePos hbaseSum hbaseFixed) 0 :=
      hout.of_le (by norm_num)
    have hlineZero :
        (0 : ℝ) • sixNodePositiveCubicGcdOppositeProbeDirection = 0 := by simp
    have houtAt : ContDiffAt ℝ 2
        (d.positiveFourLineCurrentLowerNormal
          lam base hlam hbasePos hbaseSum hbaseFixed)
        ((0 : ℝ) • sixNodePositiveCubicGcdOppositeProbeDirection) := by
      rw [hlineZero]
      exact houtTwo
    have hcomp := houtAt.comp 0 hline
    simpa only [f, Function.comp_def] using hcomp
  have hq : ContinuousAt q 0 := by
    have hline : ContinuousAt
        (fun t : ℝ ↦ t • sixNodePositiveCubicGcdOppositeProbeDirection) 0 := by
      fun_prop
    have hcomp := coeff.lowerOpposite_continuousAt.comp_of_eq hline (by simp)
    simpa only [q, Function.comp_def] using hcomp
  have hfactor : ∀ᶠ t in nhds (0 : ℝ), f t = t ^ 2 * q t := by
    have heq := (probe_tendsto
      sixNodePositiveCubicGcdOppositeProbeDirection).eventually coeff.lower_eq
    filter_upwards [heq] with t ht
    simpa [f, q] using ht
  simpa [f, q] using continuous_sq_quotient_zero_eq_half_iteratedDeriv
    hf hq hfactor

theorem upperOpposite_eq_half_iteratedDeriv
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    coeff.upperOpposite 0 = (2 : ℝ)⁻¹ * iteratedDeriv 2
      (fun t : ℝ ↦ d.positiveFourLineCurrentUpperNormal
        lam base hlam hbasePos hbaseSum hbaseFixed
          (t • sixNodePositiveCubicGcdOppositeProbeDirection)) 0 := by
  let f : ℝ → ℝ := fun t ↦ d.positiveFourLineCurrentUpperNormal
    lam base hlam hbasePos hbaseSum hbaseFixed
      (t • sixNodePositiveCubicGcdOppositeProbeDirection)
  let q : ℝ → ℝ := fun t ↦
    coeff.upperOpposite
      (t • sixNodePositiveCubicGcdOppositeProbeDirection)
  have hf : ContDiffAt ℝ 2 f 0 := by
    have hout := d.positiveFourLineCurrentUpperNormal_contDiffAt_six
      hlam hbasePos hbaseSum hbaseFixed hK hrs
    have hline : ContDiffAt ℝ 2
        (fun t : ℝ ↦ t • sixNodePositiveCubicGcdOppositeProbeDirection) 0 := by
      fun_prop
    have houtTwo : ContDiffAt ℝ 2
        (d.positiveFourLineCurrentUpperNormal
          lam base hlam hbasePos hbaseSum hbaseFixed) 0 :=
      hout.of_le (by norm_num)
    have hlineZero :
        (0 : ℝ) • sixNodePositiveCubicGcdOppositeProbeDirection = 0 := by simp
    have houtAt : ContDiffAt ℝ 2
        (d.positiveFourLineCurrentUpperNormal
          lam base hlam hbasePos hbaseSum hbaseFixed)
        ((0 : ℝ) • sixNodePositiveCubicGcdOppositeProbeDirection) := by
      rw [hlineZero]
      exact houtTwo
    have hcomp := houtAt.comp 0 hline
    simpa only [f, Function.comp_def] using hcomp
  have hq : ContinuousAt q 0 := by
    have hline : ContinuousAt
        (fun t : ℝ ↦ t • sixNodePositiveCubicGcdOppositeProbeDirection) 0 := by
      fun_prop
    have hcomp := coeff.upperOpposite_continuousAt.comp_of_eq hline (by simp)
    simpa only [q, Function.comp_def] using hcomp
  have hfactor : ∀ᶠ t in nhds (0 : ℝ), f t = t ^ 2 * q t := by
    have heq := (probe_tendsto
      sixNodePositiveCubicGcdOppositeProbeDirection).eventually coeff.upper_eq
    filter_upwards [heq] with t ht
    simpa [f, q] using ht
  simpa [f, q] using continuous_sq_quotient_zero_eq_half_iteratedDeriv
    hf hq hfactor

/-- If the two probe half-jets are the two normalized Lagrange
obstructions, every continuous four-line coefficient matrix is invertible
at the collision. -/
theorem determinant_ne_zero_of_probe_halfJets
    (coeff : PositiveFourLineCurrentNormalCoefficientData d
      lam base hlam hbasePos hbaseSum hbaseFixed)
    {rho sigma s₀ s₂ : ℝ}
    (hKfac : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma)
    (hG : sixNodeCanonicalCubic lam base =
      (X - C r₀) * (X - C r₁) * (X - C r₂))
    (hK₀ : (sixNodeExplicitRecoveredQuadratic lam base).eval r₀ ≠ 0)
    (hK₁ : (sixNodeExplicitRecoveredQuadratic lam base).eval r₁ ≠ 0)
    (hK₂ : (sixNodeExplicitRecoveredQuadratic lam base).eval r₂ ≠ 0)
    (hGrho : (sixNodeCanonicalCubic lam base).eval rho ≠ 0)
    (hGsigma : (sixNodeCanonicalCubic lam base).eval sigma ≠ 0)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hs₀ : s₀ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hprimaryLower : (2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun t : ℝ ↦ d.positiveFourLineCurrentLowerNormal
          lam base hlam hbasePos hbaseSum hbaseFixed
            (t • sixNodePositiveCubicGcdPrimaryProbeDirection)) 0 =
      sixNodeCubicGcdNormalizedObstruction
        (sixNodeCanonicalCubic lam base)
        (sixNodePositiveCubicGcdPrimaryObstruction
          (sixNodeExplicitRecoveredQuadratic lam base) r₀ r₁ r₂ s₂) rho)
    (hprimaryUpper : (2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun t : ℝ ↦ d.positiveFourLineCurrentUpperNormal
          lam base hlam hbasePos hbaseSum hbaseFixed
            (t • sixNodePositiveCubicGcdPrimaryProbeDirection)) 0 =
      sixNodeCubicGcdNormalizedObstruction
        (sixNodeCanonicalCubic lam base)
        (sixNodePositiveCubicGcdPrimaryObstruction
          (sixNodeExplicitRecoveredQuadratic lam base) r₀ r₁ r₂ s₂) sigma)
    (hoppositeLower : (2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun t : ℝ ↦ d.positiveFourLineCurrentLowerNormal
          lam base hlam hbasePos hbaseSum hbaseFixed
            (t • sixNodePositiveCubicGcdOppositeProbeDirection)) 0 =
      sixNodeCubicGcdNormalizedObstruction
        (sixNodeCanonicalCubic lam base)
        (sixNodePositiveCubicGcdOppositeObstruction
          (sixNodeExplicitRecoveredQuadratic lam base) r₀ r₁ r₂ s₀ s₂) rho)
    (hoppositeUpper : (2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun t : ℝ ↦ d.positiveFourLineCurrentUpperNormal
          lam base hlam hbasePos hbaseSum hbaseFixed
            (t • sixNodePositiveCubicGcdOppositeProbeDirection)) 0 =
      sixNodeCubicGcdNormalizedObstruction
        (sixNodeCanonicalCubic lam base)
        (sixNodePositiveCubicGcdOppositeObstruction
          (sixNodeExplicitRecoveredQuadratic lam base) r₀ r₁ r₂ s₀ s₂) sigma) :
    coeff.determinant 0 ≠ 0 := by
  rw [PositiveFourLineCurrentNormalCoefficientData.determinant]
  rw [coeff.lowerPrimary_eq_half_iteratedDeriv hKfac hrs,
    coeff.upperPrimary_eq_half_iteratedDeriv hKfac hrs,
    coeff.lowerOpposite_eq_half_iteratedDeriv hKfac hrs,
    coeff.upperOpposite_eq_half_iteratedDeriv hKfac hrs,
    hprimaryLower, hprimaryUpper, hoppositeLower, hoppositeUpper]
  exact sixNodePositiveCubicGcd_normalizedObstruction_determinant_ne_zero
    (sixNodeCanonicalCubic lam base)
    (sixNodeExplicitRecoveredQuadratic lam base)
    r₀ r₁ r₂ rho sigma s₀ s₂ hG hK₀ hK₁ hK₂ hGrho hGsigma
      hr₀r₁ hr₀r₂ hr₁r₂ hrs.ne hs₀ hs₂

end PositiveFourLineCurrentNormalCoefficientData
end SixNodeCubicGcdSplitRootData

end

end ProofProject
