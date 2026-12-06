module

public import ProofProject.SixNodeOneFaceCubicGcdProbeHalfJets

@[expose] public section


/-!
# Concrete signed one-face cubic-gcd coefficient determinant

The two signed four-line probes read the same fixed-`K` root directions as
in the positive chart.  Their four intrinsic half-jets therefore give the
same nonsingular interpolation matrix, now under boundary-regular
denominator hypotheses.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 9000000

private theorem oneFace_deriv_eq_zero_of_eventually_sq_mul_continuous
    {f q : ℝ → ℝ}
    (hq : ContinuousAt q 0)
    (hfactor : ∀ᶠ t in nhds (0 : ℝ), f t = t ^ 2 * q t) :
    deriv f 0 = 0 := by
  have hmodel : HasDerivAt (fun t : ℝ ↦ t ^ 2 * q t) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto (fun t : ℝ ↦ t * q t)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hid : Tendsto (fun t : ℝ ↦ t) (nhds (0 : ℝ)) (nhds 0) :=
        tendsto_id
      have hmul := hid.mul hq.tendsto
      have hle : nhdsWithin (0 : ℝ) {0}ᶜ ≤ nhds 0 :=
        nhdsWithin_le_nhds
      simpa using hmul.mono_left hle
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht₀
    have htne : t ≠ 0 := by simpa using ht₀
    simp [htne]
    field_simp
  have hfun : f =ᶠ[nhds (0 : ℝ)] (fun t ↦ t ^ 2 * q t) := hfactor
  rw [hfun.deriv_eq]
  exact hmodel.deriv

namespace SixNodeCubicGcdSplitRootData
namespace OneFaceFourLineCurrentNormalCoefficientData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}
variable {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
variable {hlam : Function.Injective lam} {hap : alpha ≠ pivot}
variable {hbaseAlpha : base alpha = 0}
variable {hsum : ∑ i : Fin 6, base i = 1}
variable {hdet : (finiteMomentGram 3 lam base).det ≠ 0}
variable {henergy : threeStepWeightEnergy lam base ≠ 0}
variable {hfixed : sixNodeCanonicalCubic lam base *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
    sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
variable {d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂}

private theorem oneFace_probe_tendsto
    (v : SixNodeCubicGcdFourLineSource) :
    Tendsto (fun t : ℝ ↦ t • v) (nhds 0) (nhds 0) := by
  have h : ContinuousAt (fun t : ℝ ↦ t • v) 0 := by fun_prop
  simpa using h.tendsto

/-- Both current normals have zero first derivative on both signed
determinant probe lines. -/
theorem probe_firstDerivs_eq_zero
    (coeff : OneFaceFourLineCurrentNormalCoefficientData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) :
    (deriv (fun t : ℝ ↦ d.oneFaceFourLineCurrentLowerNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
            (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection)) 0 = 0 ∧
      deriv (fun t : ℝ ↦ d.oneFaceFourLineCurrentUpperNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
            (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection)) 0 = 0) ∧
    (deriv (fun t : ℝ ↦ d.oneFaceFourLineCurrentLowerNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
            (t • sixNodeOneFaceCubicGcdOppositeProbeDirection)) 0 = 0 ∧
      deriv (fun t : ℝ ↦ d.oneFaceFourLineCurrentUpperNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
            (t • sixNodeOneFaceCubicGcdOppositeProbeDirection)) 0 = 0) := by
  have hlineContinuous (v : SixNodeCubicGcdFourLineSource) :
      ContinuousAt (fun t : ℝ ↦ t • v) 0 := by fun_prop
  have hcomp {g : SixNodeCubicGcdFourLineSource → ℝ}
      (hg : ContinuousAt g 0) (v : SixNodeCubicGcdFourLineSource) :
      ContinuousAt (fun t : ℝ ↦ g (t • v)) 0 := by
    exact hg.comp_of_eq (hlineContinuous v) (by simp)
  have hlowerPrimaryFactor : ∀ᶠ t in nhds (0 : ℝ),
      d.oneFaceFourLineCurrentLowerNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
            (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection) =
        t ^ 2 * coeff.lowerPrimary
          (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection) := by
    have heq := (oneFace_probe_tendsto
      sixNodeOneFaceCubicGcdPrimaryProbeDirection).eventually coeff.lower_eq
    filter_upwards [heq] with t ht
    simpa using ht
  have hupperPrimaryFactor : ∀ᶠ t in nhds (0 : ℝ),
      d.oneFaceFourLineCurrentUpperNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
            (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection) =
        t ^ 2 * coeff.upperPrimary
          (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection) := by
    have heq := (oneFace_probe_tendsto
      sixNodeOneFaceCubicGcdPrimaryProbeDirection).eventually coeff.upper_eq
    filter_upwards [heq] with t ht
    simpa using ht
  have hlowerOppositeFactor : ∀ᶠ t in nhds (0 : ℝ),
      d.oneFaceFourLineCurrentLowerNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
            (t • sixNodeOneFaceCubicGcdOppositeProbeDirection) =
        t ^ 2 * coeff.lowerOpposite
          (t • sixNodeOneFaceCubicGcdOppositeProbeDirection) := by
    have heq := (oneFace_probe_tendsto
      sixNodeOneFaceCubicGcdOppositeProbeDirection).eventually coeff.lower_eq
    filter_upwards [heq] with t ht
    simpa using ht
  have hupperOppositeFactor : ∀ᶠ t in nhds (0 : ℝ),
      d.oneFaceFourLineCurrentUpperNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
            (t • sixNodeOneFaceCubicGcdOppositeProbeDirection) =
        t ^ 2 * coeff.upperOpposite
          (t • sixNodeOneFaceCubicGcdOppositeProbeDirection) := by
    have heq := (oneFace_probe_tendsto
      sixNodeOneFaceCubicGcdOppositeProbeDirection).eventually coeff.upper_eq
    filter_upwards [heq] with t ht
    simpa using ht
  exact ⟨⟨
    oneFace_deriv_eq_zero_of_eventually_sq_mul_continuous
      (hcomp coeff.lowerPrimary_continuousAt
        sixNodeOneFaceCubicGcdPrimaryProbeDirection) hlowerPrimaryFactor,
    oneFace_deriv_eq_zero_of_eventually_sq_mul_continuous
      (hcomp coeff.upperPrimary_continuousAt
        sixNodeOneFaceCubicGcdPrimaryProbeDirection) hupperPrimaryFactor⟩, ⟨
    oneFace_deriv_eq_zero_of_eventually_sq_mul_continuous
      (hcomp coeff.lowerOpposite_continuousAt
        sixNodeOneFaceCubicGcdOppositeProbeDirection) hlowerOppositeFactor,
    oneFace_deriv_eq_zero_of_eventually_sq_mul_continuous
      (hcomp coeff.upperOpposite_continuousAt
        sixNodeOneFaceCubicGcdOppositeProbeDirection) hupperOppositeFactor⟩⟩

end OneFaceFourLineCurrentNormalCoefficientData
end SixNodeCubicGcdSplitRootData

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

/-- The four signed one-face determinant probe half-jets are the same two
normalized interpolation obstructions as in the positive chart. -/
theorem oneFaceFourLine_probe_halfJets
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
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hKfac : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    (hGrho : (sixNodeCanonicalCubic lam base).eval rho ≠ 0)
    (hGsigma : (sixNodeCanonicalCubic lam base).eval sigma ≠ 0)
    (coeff : OneFaceFourLineCurrentNormalCoefficientData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) :
    let K := sixNodeExplicitRecoveredQuadratic lam base
    let s₀ := deriv (fun u ↦ d.root u 0) 0
    let s₂ := deriv (fun u ↦ d.root u 4) 0
    ((2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun t : ℝ ↦ d.oneFaceFourLineCurrentLowerNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
            (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection)) 0 =
      sixNodeCubicGcdNormalizedObstruction
        (sixNodeCanonicalCubic lam base)
        (sixNodePositiveCubicGcdPrimaryObstruction K r₀ r₁ r₂ s₂) rho ∧
     (2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun t : ℝ ↦ d.oneFaceFourLineCurrentUpperNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
            (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection)) 0 =
      sixNodeCubicGcdNormalizedObstruction
        (sixNodeCanonicalCubic lam base)
        (sixNodePositiveCubicGcdPrimaryObstruction K r₀ r₁ r₂ s₂) sigma) ∧
    ((2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun t : ℝ ↦ d.oneFaceFourLineCurrentLowerNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
            (t • sixNodeOneFaceCubicGcdOppositeProbeDirection)) 0 =
      sixNodeCubicGcdNormalizedObstruction
        (sixNodeCanonicalCubic lam base)
        (sixNodePositiveCubicGcdOppositeObstruction
          K r₀ r₁ r₂ s₀ s₂) rho ∧
     (2 : ℝ)⁻¹ * iteratedDeriv 2
        (fun t : ℝ ↦ d.oneFaceFourLineCurrentUpperNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
            (t • sixNodeOneFaceCubicGcdOppositeProbeDirection)) 0 =
      sixNodeCubicGcdNormalizedObstruction
        (sixNodeCanonicalCubic lam base)
        (sixNodePositiveCubicGcdOppositeObstruction
          K r₀ r₁ r₂ s₀ s₂) sigma) := by
  dsimp only
  let K := sixNodeExplicitRecoveredQuadratic lam base
  let s₀ := deriv (fun u ↦ d.root u 0) 0
  let s₂ := deriv (fun u ↦ d.root u 4) 0
  let qP := positiveCubicGcdPrimaryRootDirection
  let qO := positiveCubicGcdOppositeRootDirection
  let pP := d.positiveCubicLineFirstJet qP
  let pO := d.positiveCubicLineFirstJet qO
  let RP := sixNodePositiveCubicGcdPrimaryObstruction K r₀ r₁ r₂ s₂
  let RO := sixNodePositiveCubicGcdOppositeObstruction
    K r₀ r₁ r₂ s₀ s₂
  have hPinterp :
      RP.eval r₀ = K.eval r₀ * (pP.eval r₀) ^ 2 ∧
        RP.eval r₁ = K.eval r₁ * (pP.eval r₁) ^ 2 ∧
        RP.eval r₂ = K.eval r₂ * (pP.eval r₂) ^ 2 := by
    simpa only [RP, pP, qP, s₂] using
      d.primaryObstruction_interpolates K
  have hOinterp :
      RO.eval r₀ = K.eval r₀ * (pO.eval r₀) ^ 2 ∧
        RO.eval r₁ = K.eval r₁ * (pO.eval r₁) ^ 2 ∧
        RO.eval r₂ = K.eval r₂ * (pO.eval r₂) ^ 2 := by
    simpa only [RO, pO, qO, s₀, s₂] using
      d.oppositeObstruction_interpolates K
  have hfirst := coeff.probe_firstDerivs_eq_zero
  have hPLower : deriv (fun t : ℝ ↦
      sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
        (d.oneFaceRootKChart
          hlam hap hbaseAlpha hsum hdet henergy hfixed
            (sixNodeOneFaceRootKScalarLine qP t))) 0 = 0 := by
    simpa [oneFaceFourLineCurrentLowerNormal, oneFaceFourLineChart, qP]
      using hfirst.1.1
  have hPUpper : deriv (fun t : ℝ ↦
      sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
        (d.oneFaceRootKChart
          hlam hap hbaseAlpha hsum hdet henergy hfixed
            (sixNodeOneFaceRootKScalarLine qP t))) 0 = 0 := by
    simpa [oneFaceFourLineCurrentUpperNormal, oneFaceFourLineChart, qP]
      using hfirst.1.2
  have hOLower : deriv (fun t : ℝ ↦
      sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
        (d.oneFaceRootKChart
          hlam hap hbaseAlpha hsum hdet henergy hfixed
            (sixNodeOneFaceRootKScalarLine qO t))) 0 = 0 := by
    simpa [oneFaceFourLineCurrentLowerNormal, oneFaceFourLineChart, qO]
      using hfirst.2.1
  have hOUpper : deriv (fun t : ℝ ↦
      sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
        (d.oneFaceRootKChart
          hlam hap hbaseAlpha hsum hdet henergy hfixed
            (sixNodeOneFaceRootKScalarLine qO t))) 0 = 0 := by
    simpa [oneFaceFourLineCurrentUpperNormal, oneFaceFourLineChart, qO]
      using hfirst.2.2
  have hPrimary := d.oneFaceRootKScalarLine_currentNormal_halfJets
    hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
      hself hPzero hKfac hrs qP pP RP
    (fun x ↦ by
      simpa only [pP, qP] using d.deriv_positiveCubic_line_eval qP x)
    (by simpa only [RP] using
      (primaryObstruction_natDegree_le_two
        (r₀ := r₀) (r₁ := r₁) (r₂ := r₂) K s₂))
    hPinterp.1 hPinterp.2.1 hPinterp.2.2
    hr₀r₁ hr₀r₂ hr₁r₂ hGrho hGsigma hPLower hPUpper
  have hOpposite := d.oneFaceRootKScalarLine_currentNormal_halfJets
    hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
      hself hPzero hKfac hrs qO pO RO
    (fun x ↦ by
      simpa only [pO, qO] using d.deriv_positiveCubic_line_eval qO x)
    (by simpa only [RO] using
      (oppositeObstruction_natDegree_le_two
        (r₀ := r₀) (r₁ := r₁) (r₂ := r₂) K s₀ s₂))
    hOinterp.1 hOinterp.2.1 hOinterp.2.2
    hr₀r₁ hr₀r₂ hr₁r₂ hGrho hGsigma hOLower hOUpper
  exact ⟨⟨
    by simpa [oneFaceFourLineCurrentLowerNormal, oneFaceFourLineChart,
      qP, RP, K, s₂] using hPrimary.1,
    by simpa [oneFaceFourLineCurrentUpperNormal, oneFaceFourLineChart,
      qP, RP, K, s₂] using hPrimary.2⟩, ⟨
    by simpa [oneFaceFourLineCurrentLowerNormal, oneFaceFourLineChart,
      qO, RO, K, s₀, s₂] using hOpposite.1,
    by simpa [oneFaceFourLineCurrentUpperNormal, oneFaceFourLineChart,
      qO, RO, K, s₀, s₂] using hOpposite.2⟩⟩

namespace OneFaceFourLineCurrentNormalCoefficientData

/-- Every signed one-face cubic-gcd coefficient matrix is invertible once
the displayed cubic and recovered quadratic have no common root. -/
theorem determinant_ne_zero_actual
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂}
    {hlam : Function.Injective lam} {hap : alpha ≠ pivot}
    {hbaseAlpha : base alpha = 0}
    {hsum : ∑ i : Fin 6, base i = 1}
    {hdet : (finiteMomentGram 3 lam base).det ≠ 0}
    {henergy : threeStepWeightEnergy lam base ≠ 0}
    {hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
    (coeff : OneFaceFourLineCurrentNormalCoefficientData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hKfac : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma)
    (hK₀ : (sixNodeExplicitRecoveredQuadratic lam base).eval r₀ ≠ 0)
    (hK₁ : (sixNodeExplicitRecoveredQuadratic lam base).eval r₁ ≠ 0)
    (hK₂ : (sixNodeExplicitRecoveredQuadratic lam base).eval r₂ ≠ 0)
    (hGrho : (sixNodeCanonicalCubic lam base).eval rho ≠ 0)
    (hGsigma : (sixNodeCanonicalCubic lam base).eval sigma ≠ 0)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂) :
    coeff.determinant 0 ≠ 0 := by
  have hG : sixNodeCanonicalCubic lam base =
      (X - C r₀) * (X - C r₁) * (X - C r₂) := by
    rw [← hPzero]
    exact d.positiveCubic_zero
  have hjets := d.oneFaceFourLine_probe_halfJets
    hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
      hself hPzero hKfac hrs hr₀r₁ hr₀r₂ hr₁r₂ hGrho hGsigma coeff
  apply coeff.determinant_ne_zero_of_probe_halfJets
    hdetNext henergyNext hKfac hrs
  rw [hjets.1.1, hjets.1.2, hjets.2.1, hjets.2.2]
  exact sixNodePositiveCubicGcd_normalizedObstruction_determinant_ne_zero
    (sixNodeCanonicalCubic lam base)
    (sixNodeExplicitRecoveredQuadratic lam base)
    r₀ r₁ r₂ rho sigma
      (deriv (fun u ↦ d.root u 0) 0)
      (deriv (fun u ↦ d.root u 4) 0)
    hG hK₀ hK₁ hK₂ hGrho hGsigma hr₀r₁ hr₀r₂ hr₁r₂
      hrs.ne d.tied_firstJets.1 d.tied_firstJets.2.2.2.2.1

end OneFaceFourLineCurrentNormalCoefficientData

end SixNodeCubicGcdSplitRootData

end

end ProofProject
