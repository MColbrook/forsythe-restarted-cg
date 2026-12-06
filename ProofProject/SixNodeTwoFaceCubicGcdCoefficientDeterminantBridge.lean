module

public import ProofProject.SixNodeTwoFaceCubicGcdGeneratorChange
public import ProofProject.SixNodePositiveCubicGcdCoefficientDeterminantBridge

@[expose] public section


/-!
# Reading the two-face coefficient determinant from scalar probes

The two standard four-line probes make one complete-intersection generator
equal to `t^2` and kill the other.  Hence every continuous first-order
division matrix is read intrinsically from four half-second derivatives.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

set_option maxHeartbeats 5000000

/-- Two-face source direction on which the primary generator is `t^2`. -/
def sixNodeTwoFaceCubicGcdPrimaryProbeDirection :
    SixNodeCubicGcdFourLineSource :=
  (((0, 0), 0), 1)

/-- Two-face source direction on which the opposite generator is `t^2`. -/
def sixNodeTwoFaceCubicGcdOppositeProbeDirection :
    SixNodeCubicGcdFourLineSource :=
  (((0, 1), 1), 0)

@[simp]
theorem sixNodeTwoFaceCubicGcd_primaryProbe_generators (t : ℝ) :
    sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator
          (t • sixNodeTwoFaceCubicGcdPrimaryProbeDirection) = t ^ 2 ∧
      sixNodeTwoFaceCubicGcdFourLineOppositeGenerator
          (t • sixNodeTwoFaceCubicGcdPrimaryProbeDirection) = 0 := by
  simp [sixNodeTwoFaceCubicGcdPrimaryProbeDirection,
    sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator,
    sixNodeTwoFaceCubicGcdFourLineOppositeGenerator]
  ring

@[simp]
theorem sixNodeTwoFaceCubicGcd_oppositeProbe_generators (t : ℝ) :
    sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator
          (t • sixNodeTwoFaceCubicGcdOppositeProbeDirection) = 0 ∧
      sixNodeTwoFaceCubicGcdFourLineOppositeGenerator
          (t • sixNodeTwoFaceCubicGcdOppositeProbeDirection) = t ^ 2 := by
  simp [sixNodeTwoFaceCubicGcdOppositeProbeDirection,
    sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator,
    sixNodeTwoFaceCubicGcdFourLineOppositeGenerator]
  ring

private theorem twoFace_probe_tendsto
    (v : SixNodeCubicGcdFourLineSource) :
    Tendsto (fun t : ℝ ↦ t • v) (nhds 0) (nhds 0) := by
  have h : ContinuousAt (fun t : ℝ ↦ t • v) 0 := by fun_prop
  simpa using h.tendsto

private theorem twoFace_coefficient_eq_half_iteratedDeriv_of_probe
    {normal q r g h : SixNodeCubicGcdFourLineSource → ℝ}
    (hnormal : ContDiffAt ℝ 2 normal 0)
    (hq : ContinuousAt q 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      normal x = g x * q x + h x * r x)
    (v : SixNodeCubicGcdFourLineSource)
    (hg : ∀ t : ℝ, g (t • v) = t ^ 2)
    (hh : ∀ t : ℝ, h (t • v) = 0) :
    q 0 = (2 : ℝ)⁻¹ * iteratedDeriv 2
      (fun t : ℝ ↦ normal (t • v)) 0 := by
  let f : ℝ → ℝ := fun t ↦ normal (t • v)
  let qline : ℝ → ℝ := fun t ↦ q (t • v)
  have hline : ContDiffAt ℝ 2 (fun t : ℝ ↦ t • v) 0 := by fun_prop
  have hf : ContDiffAt ℝ 2 f 0 := by
    have hnormalAt : ContDiffAt ℝ 2 normal ((0 : ℝ) • v) := by
      simpa using hnormal
    simpa only [f, Function.comp_def] using hnormalAt.comp 0 hline
  have hqline : ContinuousAt qline 0 := by
    have hl : ContinuousAt (fun t : ℝ ↦ t • v) 0 := by fun_prop
    simpa only [qline, Function.comp_def] using hq.comp_of_eq hl (by simp)
  have hfactor : ∀ᶠ t in nhds (0 : ℝ), f t = t ^ 2 * qline t := by
    have heq := (twoFace_probe_tendsto v).eventually hdecomp
    filter_upwards [heq] with t ht
    rw [hg t, hh t] at ht
    simpa [f, qline] using ht
  simpa [f, qline] using
    continuous_sq_quotient_zero_eq_half_iteratedDeriv hf hqline hfactor

private theorem twoFace_deriv_eq_zero_of_eventually_sq_mul_continuous
    {f q : ℝ → ℝ}
    (hq : ContinuousAt q 0)
    (hfactor : ∀ᶠ t in nhds (0 : ℝ), f t = t ^ 2 * q t) :
    deriv f 0 = 0 := by
  have hmodel : HasDerivAt (fun t : ℝ ↦ t ^ 2 * q t) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto (fun t : ℝ ↦ t * q t)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hmul := tendsto_id.mul hq.tendsto
      simpa using hmul.mono_left nhdsWithin_le_nhds
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht₀
    have htne : t ≠ 0 := by simpa using ht₀
    simp [htne]
    field_simp
  have hfun : f =ᶠ[nhds (0 : ℝ)] (fun t ↦ t ^ 2 * q t) := hfactor
  rw [hfun.deriv_eq]
  exact hmodel.deriv

namespace SixNodeCubicGcdSplitRootData
namespace TwoFaceFourLineCurrentNormalCoefficientData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}
variable {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
variable {hlam : Function.Injective lam} {hgb : gamma ≠ beta}
variable {hgp : gamma ≠ pivot} {hbp : beta ≠ pivot}
variable {hbaseGamma : base gamma = 0} {hbaseBeta : base beta = 0}
variable {hsum : ∑ i : Fin 6, base i = 1}
variable {hdet : (finiteMomentGram 3 lam base).det ≠ 0}
variable {henergy : threeStepWeightEnergy lam base ≠ 0}
variable {hfixed : sixNodeCanonicalCubic lam base *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
    sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
variable {d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂}

/-- Both current normals have zero first derivative on both determinant
probe lines. -/
theorem probe_firstDerivs_eq_zero
    (coeff : TwoFaceFourLineCurrentNormalCoefficientData d lam base
      gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
        henergy hfixed) :
    (deriv (fun t : ℝ ↦ d.twoFaceFourLineCurrentLowerNormal lam base
          gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
            henergy hfixed
            (t • sixNodeTwoFaceCubicGcdPrimaryProbeDirection)) 0 = 0 ∧
      deriv (fun t : ℝ ↦ d.twoFaceFourLineCurrentUpperNormal lam base
          gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
            henergy hfixed
            (t • sixNodeTwoFaceCubicGcdPrimaryProbeDirection)) 0 = 0) ∧
    (deriv (fun t : ℝ ↦ d.twoFaceFourLineCurrentLowerNormal lam base
          gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
            henergy hfixed
            (t • sixNodeTwoFaceCubicGcdOppositeProbeDirection)) 0 = 0 ∧
      deriv (fun t : ℝ ↦ d.twoFaceFourLineCurrentUpperNormal lam base
          gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
            henergy hfixed
            (t • sixNodeTwoFaceCubicGcdOppositeProbeDirection)) 0 = 0) := by
  have hcomp {q : SixNodeCubicGcdFourLineSource → ℝ}
      (hq : ContDiffAt ℝ 0 q 0) (v : SixNodeCubicGcdFourLineSource) :
      ContinuousAt (fun t : ℝ ↦ q (t • v)) 0 := by
    have hl : ContinuousAt (fun t : ℝ ↦ t • v) 0 := by fun_prop
    exact hq.continuousAt.comp_of_eq hl (by simp)
  have factor {normal q r : SixNodeCubicGcdFourLineSource → ℝ}
      (heq : ∀ᶠ x in nhds 0,
        normal x = sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator x * q x +
          sixNodeTwoFaceCubicGcdFourLineOppositeGenerator x * r x)
      (v : SixNodeCubicGcdFourLineSource)
      (hg : ∀ t : ℝ,
        sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator (t • v) = t^2)
      (hh : ∀ t : ℝ,
        sixNodeTwoFaceCubicGcdFourLineOppositeGenerator (t • v) = 0) :
      ∀ᶠ t in nhds (0 : ℝ), normal (t • v) = t^2 * q (t • v) := by
    have hpull := (twoFace_probe_tendsto v).eventually heq
    filter_upwards [hpull] with t ht
    rw [hg t, hh t] at ht
    simpa using ht
  have factorSwap {normal q r : SixNodeCubicGcdFourLineSource → ℝ}
      (heq : ∀ᶠ x in nhds 0,
        normal x = sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator x * q x +
          sixNodeTwoFaceCubicGcdFourLineOppositeGenerator x * r x)
      (v : SixNodeCubicGcdFourLineSource)
      (hg : ∀ t : ℝ,
        sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator (t • v) = 0)
      (hh : ∀ t : ℝ,
        sixNodeTwoFaceCubicGcdFourLineOppositeGenerator (t • v) = t^2) :
      ∀ᶠ t in nhds (0 : ℝ), normal (t • v) = t^2 * r (t • v) := by
    have hpull := (twoFace_probe_tendsto v).eventually heq
    filter_upwards [hpull] with t ht
    rw [hg t, hh t] at ht
    simpa [mul_comm] using ht
  exact ⟨⟨
    twoFace_deriv_eq_zero_of_eventually_sq_mul_continuous
      (hcomp coeff.lowerPrimary_contDiffAt_zero _)
      (factor coeff.lower_eq _
        (fun t ↦ (sixNodeTwoFaceCubicGcd_primaryProbe_generators t).1)
        (fun t ↦ (sixNodeTwoFaceCubicGcd_primaryProbe_generators t).2)),
    twoFace_deriv_eq_zero_of_eventually_sq_mul_continuous
      (hcomp coeff.upperPrimary_contDiffAt_zero _)
      (factor coeff.upper_eq _
        (fun t ↦ (sixNodeTwoFaceCubicGcd_primaryProbe_generators t).1)
        (fun t ↦ (sixNodeTwoFaceCubicGcd_primaryProbe_generators t).2))⟩, ⟨
    twoFace_deriv_eq_zero_of_eventually_sq_mul_continuous
      (hcomp coeff.lowerOpposite_contDiffAt_zero _)
      (factorSwap coeff.lower_eq _
        (fun t ↦ (sixNodeTwoFaceCubicGcd_oppositeProbe_generators t).1)
        (fun t ↦ (sixNodeTwoFaceCubicGcd_oppositeProbe_generators t).2)),
    twoFace_deriv_eq_zero_of_eventually_sq_mul_continuous
      (hcomp coeff.upperOpposite_contDiffAt_zero _)
      (factorSwap coeff.upper_eq _
        (fun t ↦ (sixNodeTwoFaceCubicGcd_oppositeProbe_generators t).1)
        (fun t ↦ (sixNodeTwoFaceCubicGcd_oppositeProbe_generators t).2))⟩⟩

/-- A nonzero determinant of the four intrinsic probe half-jets forces the
base division matrix to be invertible. -/
theorem determinant_ne_zero_of_probe_halfJets
    (coeff : TwoFaceFourLineCurrentNormalCoefficientData d lam base
      gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
        henergy hfixed)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hprobe :
      ((2 : ℝ)⁻¹ * iteratedDeriv 2
          (fun t : ℝ ↦ d.twoFaceFourLineCurrentLowerNormal lam base
            gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
              henergy hfixed
              (t • sixNodeTwoFaceCubicGcdPrimaryProbeDirection)) 0) *
        ((2 : ℝ)⁻¹ * iteratedDeriv 2
          (fun t : ℝ ↦ d.twoFaceFourLineCurrentUpperNormal lam base
            gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
              henergy hfixed
              (t • sixNodeTwoFaceCubicGcdOppositeProbeDirection)) 0) -
        ((2 : ℝ)⁻¹ * iteratedDeriv 2
          (fun t : ℝ ↦ d.twoFaceFourLineCurrentLowerNormal lam base
            gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
              henergy hfixed
              (t • sixNodeTwoFaceCubicGcdOppositeProbeDirection)) 0) *
        ((2 : ℝ)⁻¹ * iteratedDeriv 2
          (fun t : ℝ ↦ d.twoFaceFourLineCurrentUpperNormal lam base
            gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
              henergy hfixed
              (t • sixNodeTwoFaceCubicGcdPrimaryProbeDirection)) 0) ≠ 0) :
    coeff.determinant 0 ≠ 0 := by
  have hLP := twoFace_coefficient_eq_half_iteratedDeriv_of_probe
    (normal := d.twoFaceFourLineCurrentLowerNormal lam base gamma beta pivot
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
    (q := coeff.lowerPrimary) (r := coeff.lowerOpposite)
    (g := sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator)
    (h := sixNodeTwoFaceCubicGcdFourLineOppositeGenerator)
    ((d.twoFaceFourLineCurrentLowerNormal_contDiffAt_six
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed).of_le (by norm_num))
    coeff.lowerPrimary_contDiffAt_zero.continuousAt coeff.lower_eq _
    (fun t ↦ (sixNodeTwoFaceCubicGcd_primaryProbe_generators t).1)
    (fun t ↦ (sixNodeTwoFaceCubicGcd_primaryProbe_generators t).2)
  have hUP := twoFace_coefficient_eq_half_iteratedDeriv_of_probe
    (normal := d.twoFaceFourLineCurrentUpperNormal lam base gamma beta pivot
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
    (q := coeff.upperPrimary) (r := coeff.upperOpposite)
    (g := sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator)
    (h := sixNodeTwoFaceCubicGcdFourLineOppositeGenerator)
    ((d.twoFaceFourLineCurrentUpperNormal_contDiffAt_six
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed).of_le (by norm_num))
    coeff.upperPrimary_contDiffAt_zero.continuousAt coeff.upper_eq _
    (fun t ↦ (sixNodeTwoFaceCubicGcd_primaryProbe_generators t).1)
    (fun t ↦ (sixNodeTwoFaceCubicGcd_primaryProbe_generators t).2)
  have hLO := twoFace_coefficient_eq_half_iteratedDeriv_of_probe
    (normal := d.twoFaceFourLineCurrentLowerNormal lam base gamma beta pivot
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
    (q := coeff.lowerOpposite) (r := coeff.lowerPrimary)
    (g := sixNodeTwoFaceCubicGcdFourLineOppositeGenerator)
    (h := sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator)
    ((d.twoFaceFourLineCurrentLowerNormal_contDiffAt_six
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed).of_le (by norm_num))
    coeff.lowerOpposite_contDiffAt_zero.continuousAt
    (by filter_upwards [coeff.lower_eq] with x hx; rw [hx]; ring) _
    (fun t ↦ (sixNodeTwoFaceCubicGcd_oppositeProbe_generators t).2)
    (fun t ↦ (sixNodeTwoFaceCubicGcd_oppositeProbe_generators t).1)
  have hUO := twoFace_coefficient_eq_half_iteratedDeriv_of_probe
    (normal := d.twoFaceFourLineCurrentUpperNormal lam base gamma beta pivot
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
    (q := coeff.upperOpposite) (r := coeff.upperPrimary)
    (g := sixNodeTwoFaceCubicGcdFourLineOppositeGenerator)
    (h := sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator)
    ((d.twoFaceFourLineCurrentUpperNormal_contDiffAt_six
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed).of_le (by norm_num))
    coeff.upperOpposite_contDiffAt_zero.continuousAt
    (by filter_upwards [coeff.upper_eq] with x hx; rw [hx]; ring) _
    (fun t ↦ (sixNodeTwoFaceCubicGcd_oppositeProbe_generators t).2)
    (fun t ↦ (sixNodeTwoFaceCubicGcd_oppositeProbe_generators t).1)
  rw [determinant, hLP, hUP, hLO, hUO]
  exact hprobe

end TwoFaceFourLineCurrentNormalCoefficientData
end SixNodeCubicGcdSplitRootData

end

end ProofProject
