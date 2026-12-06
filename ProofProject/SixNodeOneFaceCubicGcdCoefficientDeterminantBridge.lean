module

public import ProofProject.SixNodeOneFaceCubicGcdGeneratorChange
public import ProofProject.SixNodePositiveCubicGcdCoefficientDeterminantBridge

@[expose] public section


/-!
# Reading the signed one-face coefficient determinant from two scalar curves

The same two four-line probes used in the positive chart keep both passive
one-face coordinates fixed.  On one probe the primary complete-intersection
generator is `t²` and the opposite generator vanishes; on the other probe the
roles are reversed.  Consequently the four entries of the continuous
current-normal division matrix are intrinsic half-second derivatives even at
the signed boundary chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

set_option maxHeartbeats 4000000

/-- Signed one-face source direction on which the primary generator is `t²`. -/
def sixNodeOneFaceCubicGcdPrimaryProbeDirection :
    SixNodeCubicGcdFourLineSource :=
  (((0, 0), 0), 1)

/-- Signed one-face source direction on which the opposite generator is `t²`. -/
def sixNodeOneFaceCubicGcdOppositeProbeDirection :
    SixNodeCubicGcdFourLineSource :=
  (((0, 1), 1), 0)

@[simp]
theorem sixNodeOneFaceCubicGcd_primaryProbe_generators (t : ℝ) :
    sixNodeOneFaceCubicGcdFourLinePrimaryGenerator
          (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection) = t ^ 2 ∧
      sixNodeOneFaceCubicGcdFourLineOppositeGenerator
          (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection) = 0 := by
  simp [sixNodeOneFaceCubicGcdPrimaryProbeDirection,
    sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
    sixNodeOneFaceCubicGcdFourLineOppositeGenerator]
  ring

@[simp]
theorem sixNodeOneFaceCubicGcd_oppositeProbe_generators (t : ℝ) :
    sixNodeOneFaceCubicGcdFourLinePrimaryGenerator
          (t • sixNodeOneFaceCubicGcdOppositeProbeDirection) = 0 ∧
      sixNodeOneFaceCubicGcdFourLineOppositeGenerator
          (t • sixNodeOneFaceCubicGcdOppositeProbeDirection) = t ^ 2 := by
  simp [sixNodeOneFaceCubicGcdOppositeProbeDirection,
    sixNodeOneFaceCubicGcdFourLinePrimaryGenerator,
    sixNodeOneFaceCubicGcdFourLineOppositeGenerator]
  ring

private theorem oneFace_probe_tendsto
    (v : SixNodeCubicGcdFourLineSource) :
    Tendsto (fun t : ℝ ↦ t • v) (nhds 0) (nhds 0) := by
  have h : ContinuousAt (fun t : ℝ ↦ t • v) 0 := by fun_prop
  simpa using h.tendsto

private theorem oneFace_coefficient_eq_half_iteratedDeriv_of_probe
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
  have hline : ContDiffAt ℝ 2 (fun t : ℝ ↦ t • v) 0 := by
    fun_prop
  have hnormalAt : ContDiffAt ℝ 2 normal ((0 : ℝ) • v) := by
    simpa using hnormal
  have hf : ContDiffAt ℝ 2 f 0 := by
    have hcomp := hnormalAt.comp 0 hline
    simpa only [f, Function.comp_def] using hcomp
  have hqline : ContinuousAt qline 0 := by
    have hlineContinuous : ContinuousAt (fun t : ℝ ↦ t • v) 0 := by
      fun_prop
    have hcomp := hq.comp_of_eq hlineContinuous (by simp)
    simpa only [qline, Function.comp_def] using hcomp
  have hfactor : ∀ᶠ t in nhds (0 : ℝ),
      f t = t ^ 2 * qline t := by
    have heq := (oneFace_probe_tendsto v).eventually hdecomp
    filter_upwards [heq] with t ht
    rw [hg t, hh t] at ht
    simpa [f, qline] using ht
  simpa [f, qline] using
    continuous_sq_quotient_zero_eq_half_iteratedDeriv hf hqline hfactor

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

/-- The lower-primary matrix entry is the lower-normal half jet on the
primary signed probe. -/
theorem lowerPrimary_eq_half_iteratedDeriv
    (coeff : OneFaceFourLineCurrentNormalCoefficientData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    coeff.lowerPrimary 0 = (2 : ℝ)⁻¹ * iteratedDeriv 2
      (fun t : ℝ ↦ d.oneFaceFourLineCurrentLowerNormal
        lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
          (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection)) 0 := by
  apply oneFace_coefficient_eq_half_iteratedDeriv_of_probe
    (normal := d.oneFaceFourLineCurrentLowerNormal
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (q := coeff.lowerPrimary) (r := coeff.lowerOpposite)
    (g := sixNodeOneFaceCubicGcdFourLinePrimaryGenerator)
    (h := sixNodeOneFaceCubicGcdFourLineOppositeGenerator)
  · exact (d.oneFaceFourLineCurrentLowerNormal_contDiffAt_six
      hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
        hK hrs).of_le (by norm_num)
  · exact coeff.lowerPrimary_continuousAt
  · exact coeff.lower_eq
  · exact fun t ↦ (sixNodeOneFaceCubicGcd_primaryProbe_generators t).1
  · exact fun t ↦ (sixNodeOneFaceCubicGcd_primaryProbe_generators t).2

/-- The upper-primary matrix entry is the upper-normal half jet on the
primary signed probe. -/
theorem upperPrimary_eq_half_iteratedDeriv
    (coeff : OneFaceFourLineCurrentNormalCoefficientData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    coeff.upperPrimary 0 = (2 : ℝ)⁻¹ * iteratedDeriv 2
      (fun t : ℝ ↦ d.oneFaceFourLineCurrentUpperNormal
        lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
          (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection)) 0 := by
  apply oneFace_coefficient_eq_half_iteratedDeriv_of_probe
    (normal := d.oneFaceFourLineCurrentUpperNormal
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (q := coeff.upperPrimary) (r := coeff.upperOpposite)
    (g := sixNodeOneFaceCubicGcdFourLinePrimaryGenerator)
    (h := sixNodeOneFaceCubicGcdFourLineOppositeGenerator)
  · exact (d.oneFaceFourLineCurrentUpperNormal_contDiffAt_six
      hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
        hK hrs).of_le (by norm_num)
  · exact coeff.upperPrimary_continuousAt
  · exact coeff.upper_eq
  · exact fun t ↦ (sixNodeOneFaceCubicGcd_primaryProbe_generators t).1
  · exact fun t ↦ (sixNodeOneFaceCubicGcd_primaryProbe_generators t).2

/-- The lower-opposite matrix entry is the lower-normal half jet on the
opposite signed probe. -/
theorem lowerOpposite_eq_half_iteratedDeriv
    (coeff : OneFaceFourLineCurrentNormalCoefficientData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    coeff.lowerOpposite 0 = (2 : ℝ)⁻¹ * iteratedDeriv 2
      (fun t : ℝ ↦ d.oneFaceFourLineCurrentLowerNormal
        lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
          (t • sixNodeOneFaceCubicGcdOppositeProbeDirection)) 0 := by
  apply oneFace_coefficient_eq_half_iteratedDeriv_of_probe
    (normal := d.oneFaceFourLineCurrentLowerNormal
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (q := coeff.lowerOpposite) (r := coeff.lowerPrimary)
    (g := sixNodeOneFaceCubicGcdFourLineOppositeGenerator)
    (h := sixNodeOneFaceCubicGcdFourLinePrimaryGenerator)
  · exact (d.oneFaceFourLineCurrentLowerNormal_contDiffAt_six
      hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
        hK hrs).of_le (by norm_num)
  · exact coeff.lowerOpposite_continuousAt
  · filter_upwards [coeff.lower_eq] with x hx
    rw [hx]
    ring
  · exact fun t ↦ (sixNodeOneFaceCubicGcd_oppositeProbe_generators t).2
  · exact fun t ↦ (sixNodeOneFaceCubicGcd_oppositeProbe_generators t).1

/-- The upper-opposite matrix entry is the upper-normal half jet on the
opposite signed probe. -/
theorem upperOpposite_eq_half_iteratedDeriv
    (coeff : OneFaceFourLineCurrentNormalCoefficientData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma) :
    coeff.upperOpposite 0 = (2 : ℝ)⁻¹ * iteratedDeriv 2
      (fun t : ℝ ↦ d.oneFaceFourLineCurrentUpperNormal
        lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
          (t • sixNodeOneFaceCubicGcdOppositeProbeDirection)) 0 := by
  apply oneFace_coefficient_eq_half_iteratedDeriv_of_probe
    (normal := d.oneFaceFourLineCurrentUpperNormal
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (q := coeff.upperOpposite) (r := coeff.upperPrimary)
    (g := sixNodeOneFaceCubicGcdFourLineOppositeGenerator)
    (h := sixNodeOneFaceCubicGcdFourLinePrimaryGenerator)
  · exact (d.oneFaceFourLineCurrentUpperNormal_contDiffAt_six
      hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
        hK hrs).of_le (by norm_num)
  · exact coeff.upperOpposite_continuousAt
  · filter_upwards [coeff.upper_eq] with x hx
    rw [hx]
    ring
  · exact fun t ↦ (sixNodeOneFaceCubicGcd_oppositeProbe_generators t).2
  · exact fun t ↦ (sixNodeOneFaceCubicGcd_oppositeProbe_generators t).1

/-- A nonzero determinant of the intrinsic four probe half-jets forces every
continuous one-face division matrix to be invertible at the collision. -/
theorem determinant_ne_zero_of_probe_halfJets
    (coeff : OneFaceFourLineCurrentNormalCoefficientData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)) (hrs : rho < sigma)
    (hprobe :
      ((2 : ℝ)⁻¹ * iteratedDeriv 2
          (fun t : ℝ ↦ d.oneFaceFourLineCurrentLowerNormal
            lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
              (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection)) 0) *
        ((2 : ℝ)⁻¹ * iteratedDeriv 2
          (fun t : ℝ ↦ d.oneFaceFourLineCurrentUpperNormal
            lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
              (t • sixNodeOneFaceCubicGcdOppositeProbeDirection)) 0) -
        ((2 : ℝ)⁻¹ * iteratedDeriv 2
          (fun t : ℝ ↦ d.oneFaceFourLineCurrentLowerNormal
            lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
              (t • sixNodeOneFaceCubicGcdOppositeProbeDirection)) 0) *
        ((2 : ℝ)⁻¹ * iteratedDeriv 2
          (fun t : ℝ ↦ d.oneFaceFourLineCurrentUpperNormal
            lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
              (t • sixNodeOneFaceCubicGcdPrimaryProbeDirection)) 0) ≠ 0) :
    coeff.determinant 0 ≠ 0 := by
  rw [determinant]
  rw [coeff.lowerPrimary_eq_half_iteratedDeriv hdetNext henergyNext hK hrs,
    coeff.upperPrimary_eq_half_iteratedDeriv hdetNext henergyNext hK hrs,
    coeff.lowerOpposite_eq_half_iteratedDeriv hdetNext henergyNext hK hrs,
    coeff.upperOpposite_eq_half_iteratedDeriv hdetNext henergyNext hK hrs]
  exact hprobe

end OneFaceFourLineCurrentNormalCoefficientData
end SixNodeCubicGcdSplitRootData

end

end ProofProject
