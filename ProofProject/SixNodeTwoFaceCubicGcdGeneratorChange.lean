module

public import ProofProject.FourLineCompleteIntersectionFirstOrderDivision
public import ProofProject.SixNodeTwoFaceCubicGcdFourLineActual

@[expose] public section


/-!
# Current-normal generator change on the signed two-face cubic-gcd chart

The two current moving-root normals vanish on all four fixed-factor
allocation lines.  Smooth first-order division therefore expresses them in
the complete-intersection generators `((b-c-d)*b, c*d)`.  A nonzero base
determinant gives the reverse continuous generator change.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

/-- First complete-intersection generator in the signed two-face chart. -/
def sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  (x.2 - x.1.1.2 - x.1.2) * x.2

/-- Second complete-intersection generator in the signed two-face chart. -/
def sixNodeTwoFaceCubicGcdFourLineOppositeGenerator
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  x.1.1.2 * x.1.2

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Current lower moving normal pulled back to the two-face four-line chart. -/
def twoFaceFourLineCurrentLowerNormal
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  sixNodeSignedEndpointCurrentLowerMovingNormal lam base gamma beta pivot
    (d.twoFaceFourLineChart
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed x)

/-- Current upper moving normal pulled back to the two-face four-line chart. -/
def twoFaceFourLineCurrentUpperNormal
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  sixNodeSignedEndpointCurrentUpperMovingNormal lam base gamma beta pivot
    (d.twoFaceFourLineChart
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed x)

/-- Continuous coefficient matrix expressing the two current normals in
the two four-line complete-intersection generators. -/
structure TwoFaceFourLineCurrentNormalCoefficientData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) where
  lowerPrimary : SixNodeCubicGcdFourLineSource → ℝ
  lowerOpposite : SixNodeCubicGcdFourLineSource → ℝ
  upperPrimary : SixNodeCubicGcdFourLineSource → ℝ
  upperOpposite : SixNodeCubicGcdFourLineSource → ℝ
  lowerPrimary_contDiffAt_zero : ContDiffAt ℝ 0 lowerPrimary 0
  lowerOpposite_contDiffAt_zero : ContDiffAt ℝ 0 lowerOpposite 0
  upperPrimary_contDiffAt_zero : ContDiffAt ℝ 0 upperPrimary 0
  upperOpposite_contDiffAt_zero : ContDiffAt ℝ 0 upperOpposite 0
  lower_eq : ∀ᶠ x in nhds 0,
    d.twoFaceFourLineCurrentLowerNormal lam base gamma beta pivot
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed x =
      sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator x * lowerPrimary x +
        sixNodeTwoFaceCubicGcdFourLineOppositeGenerator x * lowerOpposite x
  upper_eq : ∀ᶠ x in nhds 0,
    d.twoFaceFourLineCurrentUpperNormal lam base gamma beta pivot
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed x =
      sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator x * upperPrimary x +
        sixNodeTwoFaceCubicGcdFourLineOppositeGenerator x * upperOpposite x

namespace TwoFaceFourLineCurrentNormalCoefficientData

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

/-- Determinant of the current-normal coefficient matrix. -/
def determinant
    (coeff : TwoFaceFourLineCurrentNormalCoefficientData d lam base
      gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
        henergy hfixed)
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  coeff.lowerPrimary x * coeff.upperOpposite x -
    coeff.lowerOpposite x * coeff.upperPrimary x

theorem determinant_contDiffAt_zero
    (coeff : TwoFaceFourLineCurrentNormalCoefficientData d lam base
      gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
        henergy hfixed) :
    ContDiffAt ℝ 0 coeff.determinant 0 := by
  exact (coeff.lowerPrimary_contDiffAt_zero.mul
    coeff.upperOpposite_contDiffAt_zero).sub
      (coeff.lowerOpposite_contDiffAt_zero.mul
        coeff.upperPrimary_contDiffAt_zero)

theorem determinant_continuousAt
    (coeff : TwoFaceFourLineCurrentNormalCoefficientData d lam base
      gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
        henergy hfixed) :
    ContinuousAt coeff.determinant 0 :=
  coeff.determinant_contDiffAt_zero.continuousAt

/-- Continuous inverse matrix, stated directly as the two reverse
generator identities. -/
theorem exists_reverse_generator_change
    (coeff : TwoFaceFourLineCurrentNormalCoefficientData d lam base
      gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
        henergy hfixed)
    (hcoeff : coeff.determinant 0 ≠ 0) :
    ∃ primaryLower primaryUpper oppositeLower oppositeUpper :
        SixNodeCubicGcdFourLineSource → ℝ,
      ContinuousAt primaryLower 0 ∧ ContinuousAt primaryUpper 0 ∧
      ContinuousAt oppositeLower 0 ∧ ContinuousAt oppositeUpper 0 ∧
      (∀ᶠ x in nhds 0,
        sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator x =
          primaryLower x * d.twoFaceFourLineCurrentLowerNormal lam base
              gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
                hdet henergy hfixed x +
            primaryUpper x * d.twoFaceFourLineCurrentUpperNormal lam base
              gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
                hdet henergy hfixed x) ∧
      (∀ᶠ x in nhds 0,
        sixNodeTwoFaceCubicGcdFourLineOppositeGenerator x =
          oppositeLower x * d.twoFaceFourLineCurrentLowerNormal lam base
              gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
                hdet henergy hfixed x +
            oppositeUpper x * d.twoFaceFourLineCurrentUpperNormal lam base
              gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
                hdet henergy hfixed x) := by
  let primaryLower := fun x ↦ coeff.upperOpposite x / coeff.determinant x
  let primaryUpper := fun x ↦ -coeff.lowerOpposite x / coeff.determinant x
  let oppositeLower := fun x ↦ -coeff.upperPrimary x / coeff.determinant x
  let oppositeUpper := fun x ↦ coeff.lowerPrimary x / coeff.determinant x
  have hdetEvent : ∀ᶠ x in nhds 0, coeff.determinant x ≠ 0 :=
    coeff.determinant_continuousAt.tendsto.eventually (eventually_ne_nhds hcoeff)
  refine ⟨primaryLower, primaryUpper, oppositeLower, oppositeUpper,
    coeff.upperOpposite_contDiffAt_zero.continuousAt.div
      coeff.determinant_continuousAt hcoeff,
    coeff.lowerOpposite_contDiffAt_zero.continuousAt.neg.div
      coeff.determinant_continuousAt hcoeff,
    coeff.upperPrimary_contDiffAt_zero.continuousAt.neg.div
      coeff.determinant_continuousAt hcoeff,
    coeff.lowerPrimary_contDiffAt_zero.continuousAt.div
      coeff.determinant_continuousAt hcoeff, ?_, ?_⟩
  · filter_upwards [coeff.lower_eq, coeff.upper_eq, hdetEvent] with
      x hlower hupper hdetx
    simp only [sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator,
      sixNodeTwoFaceCubicGcdFourLineOppositeGenerator] at hlower hupper ⊢
    have hdetx' : coeff.lowerPrimary x * coeff.upperOpposite x -
        coeff.lowerOpposite x * coeff.upperPrimary x ≠ 0 := by
      simpa only [determinant] using hdetx
    have hdetxComm :
        coeff.upperOpposite x * coeff.lowerPrimary x -
            coeff.lowerOpposite x * coeff.upperPrimary x ≠ 0 := by
      rw [mul_comm (coeff.upperOpposite x) (coeff.lowerPrimary x)]
      exact hdetx'
    rw [hlower, hupper]
    dsimp only [primaryLower, primaryUpper]
    rw [show coeff.determinant x =
      coeff.lowerPrimary x * coeff.upperOpposite x -
        coeff.lowerOpposite x * coeff.upperPrimary x by rfl]
    calc
      (x.2 - x.1.1.2 - x.1.2) * x.2 =
          ((x.2 - x.1.1.2 - x.1.2) * x.2) * 1 := by ring
      _ = ((x.2 - x.1.1.2 - x.1.2) * x.2) *
          ((coeff.upperOpposite x * coeff.lowerPrimary x -
              coeff.lowerOpposite x * coeff.upperPrimary x) *
            (coeff.upperOpposite x * coeff.lowerPrimary x -
              coeff.lowerOpposite x * coeff.upperPrimary x)⁻¹) := by
        rw [mul_inv_cancel₀ hdetxComm]
      _ = _ := by ring
  · filter_upwards [coeff.lower_eq, coeff.upper_eq, hdetEvent] with
      x hlower hupper hdetx
    simp only [sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator,
      sixNodeTwoFaceCubicGcdFourLineOppositeGenerator] at hlower hupper ⊢
    have hdetx' : coeff.lowerPrimary x * coeff.upperOpposite x -
        coeff.lowerOpposite x * coeff.upperPrimary x ≠ 0 := by
      simpa only [determinant] using hdetx
    have hdetxComm :
        -(coeff.upperPrimary x * coeff.lowerOpposite x) +
            coeff.lowerPrimary x * coeff.upperOpposite x ≠ 0 := by
      have heq :
          -(coeff.upperPrimary x * coeff.lowerOpposite x) +
              coeff.lowerPrimary x * coeff.upperOpposite x =
            coeff.lowerPrimary x * coeff.upperOpposite x -
              coeff.lowerOpposite x * coeff.upperPrimary x := by
        ring
      rw [heq]
      exact hdetx'
    rw [hlower, hupper]
    dsimp only [oppositeLower, oppositeUpper]
    rw [show coeff.determinant x =
      coeff.lowerPrimary x * coeff.upperOpposite x -
        coeff.lowerOpposite x * coeff.upperPrimary x by rfl]
    calc
      x.1.1.2 * x.1.2 = (x.1.1.2 * x.1.2) * 1 := by ring
      _ = (x.1.1.2 * x.1.2) *
          ((-(coeff.upperPrimary x * coeff.lowerOpposite x) +
              coeff.lowerPrimary x * coeff.upperOpposite x) *
            (-(coeff.upperPrimary x * coeff.lowerOpposite x) +
              coeff.lowerPrimary x * coeff.upperOpposite x)⁻¹) := by
        rw [mul_inv_cancel₀ hdetxComm]
      _ = _ := by ring

end TwoFaceFourLineCurrentNormalCoefficientData

/-- Smoothness of the lower pulled-back current normal. -/
theorem twoFaceFourLineCurrentLowerNormal_contDiffAt_six
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 6
      (d.twoFaceFourLineCurrentLowerNormal lam base gamma beta pivot
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  have hout := contDiffAt_sixNodeSignedEndpointCurrentLowerMovingNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have hinner := d.twoFaceFourLineChart_contDiffAt_top
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hzero := d.twoFaceFourLineChart_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hout' : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot)
      (d.twoFaceFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed 0) := by
    rw [hzero]
    exact hout
  exact (hout'.comp 0 hinner).of_le (by simp)

/-- Smoothness of the upper pulled-back current normal. -/
theorem twoFaceFourLineCurrentUpperNormal_contDiffAt_six
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 6
      (d.twoFaceFourLineCurrentUpperNormal lam base gamma beta pivot
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  have hout := contDiffAt_sixNodeSignedEndpointCurrentUpperMovingNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have hinner := d.twoFaceFourLineChart_contDiffAt_top
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hzero := d.twoFaceFourLineChart_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hout' : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot)
      (d.twoFaceFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed 0) := by
    rw [hzero]
    exact hout
  exact (hout'.comp 0 hinner).of_le (by simp)

/-- The four actual allocation lines give the first-order coefficient
matrix for both current normals. -/
theorem exists_twoFaceFourLineCurrentNormalCoefficientData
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
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    Nonempty (TwoFaceFourLineCurrentNormalCoefficientData d lam base
      gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
        henergy hfixed) := by
  let lower := d.twoFaceFourLineCurrentLowerNormal lam base gamma beta pivot
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let upper := d.twoFaceFourLineCurrentUpperNormal lam base gamma beta pivot
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hlowerSmooth : ContDiffAt ℝ 6 lower 0 := by
    simpa only [lower] using d.twoFaceFourLineCurrentLowerNormal_contDiffAt_six
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed
  have hupperSmooth : ContDiffAt ℝ 6 upper 0 := by
    simpa only [upper] using d.twoFaceFourLineCurrentUpperNormal_contDiffAt_six
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed
  have hAC := d.eventually_twoFaceFourLineAC_currentMovingNormals_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hAD := d.eventually_twoFaceFourLineAD_currentMovingNormals_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hBD := d.eventually_twoFaceFourLineBD_currentMovingNormals_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hBC := d.eventually_twoFaceFourLineBC_currentMovingNormals_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hlowerAC : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      lower (((kt.1, kt.2), 0), kt.2) = 0 := hAC.mono fun _ h ↦ h.1
  have hupperAC : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      upper (((kt.1, kt.2), 0), kt.2) = 0 := hAC.mono fun _ h ↦ h.2
  have hlowerAD : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      lower (((kt.1, 0), kt.2), kt.2) = 0 := hAD.mono fun _ h ↦ h.1
  have hupperAD : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      upper (((kt.1, 0), kt.2), kt.2) = 0 := hAD.mono fun _ h ↦ h.2
  have hlowerBD : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      lower (((kt.1, 0), kt.2), 0) = 0 := hBD.mono fun _ h ↦ h.1
  have hupperBD : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      upper (((kt.1, 0), kt.2), 0) = 0 := hBD.mono fun _ h ↦ h.2
  have hlowerBC : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      lower (((kt.1, kt.2), 0), 0) = 0 := hBC.mono fun _ h ↦ h.1
  have hupperBC : ∀ᶠ kt : (Fin 2 → ℝ) × ℝ in nhds 0,
      upper (((kt.1, kt.2), 0), 0) = 0 := hBC.mono fun _ h ↦ h.2
  obtain ⟨lowerPrimary, lowerOpposite, hlowerPrimary,
      hlowerOpposite, hlowerEq⟩ :=
    exists_contDiffAt_fourLine_pair_decomposition_of_all_line_values_contDiff_zero
      (P := Fin 2 → ℝ) hlowerSmooth hlowerAD hlowerAC hlowerBD hlowerBC
  obtain ⟨upperPrimary, upperOpposite, hupperPrimary,
      hupperOpposite, hupperEq⟩ :=
    exists_contDiffAt_fourLine_pair_decomposition_of_all_line_values_contDiff_zero
      (P := Fin 2 → ℝ) hupperSmooth hupperAD hupperAC hupperBD hupperBC
  exact ⟨{
    lowerPrimary := lowerPrimary
    lowerOpposite := lowerOpposite
    upperPrimary := upperPrimary
    upperOpposite := upperOpposite
    lowerPrimary_contDiffAt_zero := hlowerPrimary
    lowerOpposite_contDiffAt_zero := hlowerOpposite
    upperPrimary_contDiffAt_zero := hupperPrimary
    upperOpposite_contDiffAt_zero := hupperOpposite
    lower_eq := by
      change ∀ᶠ x : ((((Fin 2 → ℝ) × ℝ) × ℝ) × ℝ) in
        nhds (((0, 0), 0), 0), _
      simpa only [lower, sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator,
        sixNodeTwoFaceCubicGcdFourLineOppositeGenerator] using hlowerEq
    upper_eq := by
      change ∀ᶠ x : ((((Fin 2 → ℝ) × ℝ) × ℝ) × ℝ) in
        nhds (((0, 0), 0), 0), _
      simpa only [upper, sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator,
        sixNodeTwoFaceCubicGcdFourLineOppositeGenerator] using hupperEq }⟩

end SixNodeCubicGcdSplitRootData

end

end ProofProject
