module

public import ProofProject.AnalyticFourLineFirstOrderDivision
public import ProofProject.SixNodeTwoFaceCubicGcdProbeDeterminant
public import ProofProject.SixNodeTwoFaceCubicGcdFourLineAnalyticChart

@[expose] public section


/-!
# Analytic generator change on the two-face cubic-gcd four-line chart

The four allocation-line identities admit analytic, rather than merely
continuous, first-order quotients.  The concrete probe determinant then
turns this into an analytic inverse change between the complete-intersection
generators and the two current moving normals.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 9000000

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

/-- Analytic refinement of the existing continuous coefficient matrix. -/
structure AnalyticTwoFaceFourLineCurrentNormalCoefficientData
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
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) where
  data : TwoFaceFourLineCurrentNormalCoefficientData d lam base
    gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
      henergy hfixed
  lowerPrimary_analyticAt : AnalyticAt ℝ data.lowerPrimary 0
  lowerOpposite_analyticAt : AnalyticAt ℝ data.lowerOpposite 0
  upperPrimary_analyticAt : AnalyticAt ℝ data.upperPrimary 0
  upperOpposite_analyticAt : AnalyticAt ℝ data.upperOpposite 0

/-- The actual four-line allocation identities construct the analytic
current-normal coefficient matrix. -/
theorem exists_analyticTwoFaceFourLineCurrentNormalCoefficientData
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
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    Nonempty (AnalyticTwoFaceFourLineCurrentNormalCoefficientData d
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) := by
  let chart := d.twoFaceFourLineChart
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let lower := d.twoFaceFourLineCurrentLowerNormal
    lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
      hdet henergy hfixed
  let upper := d.twoFaceFourLineCurrentUpperNormal
    lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
      hdet henergy hfixed
  have hchart : AnalyticAt ℝ chart 0 :=
    d.twoFaceFourLineChart_analyticAt
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hchart0 : chart 0 = sixNodeSignedEndpointWeightChartOrigin gamma beta :=
    d.twoFaceFourLineChart_zero
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hlower : AnalyticAt ℝ lower 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentLowerMovingNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentLowerMovingNormal
          lam base gamma beta pivot) (chart 0) := by
      rw [hchart0]
      exact hout
    exact AnalyticAt.comp (f := chart)
      (g := sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot) hout' hchart
  have hupper : AnalyticAt ℝ upper 0 := by
    have hout := analyticAt_sixNodeSignedEndpointCurrentUpperMovingNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
    have hout' : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentUpperMovingNormal
          lam base gamma beta pivot) (chart 0) := by
      rw [hchart0]
      exact hout
    exact AnalyticAt.comp (f := chart)
      (g := sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot) hout' hchart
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
  obtain ⟨lowerPrimary, lowerOpposite, hlowerPrimary,
      hlowerOpposite, hlowerEq⟩ :=
    exists_analyticAt_fourLine_pair_decomposition_of_all_line_values
      (P := Fin 2 → ℝ) hlower
        (hAD.mono fun _ hx ↦ hx.1) (hAC.mono fun _ hx ↦ hx.1)
        (hBD.mono fun _ hx ↦ hx.1) (hBC.mono fun _ hx ↦ hx.1)
  obtain ⟨upperPrimary, upperOpposite, hupperPrimary,
      hupperOpposite, hupperEq⟩ :=
    exists_analyticAt_fourLine_pair_decomposition_of_all_line_values
      (P := Fin 2 → ℝ) hupper
        (hAD.mono fun _ hx ↦ hx.2) (hAC.mono fun _ hx ↦ hx.2)
        (hBD.mono fun _ hx ↦ hx.2) (hBC.mono fun _ hx ↦ hx.2)
  let coeff : TwoFaceFourLineCurrentNormalCoefficientData d lam base
      gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet
        henergy hfixed := {
    lowerPrimary := lowerPrimary
    lowerOpposite := lowerOpposite
    upperPrimary := upperPrimary
    upperOpposite := upperOpposite
    lowerPrimary_contDiffAt_zero := by
      show ContDiffAt ℝ (0 : WithTop ℕ∞) lowerPrimary 0
      exact hlowerPrimary.contDiffAt
    lowerOpposite_contDiffAt_zero := by
      show ContDiffAt ℝ (0 : WithTop ℕ∞) lowerOpposite 0
      exact hlowerOpposite.contDiffAt
    upperPrimary_contDiffAt_zero := by
      show ContDiffAt ℝ (0 : WithTop ℕ∞) upperPrimary 0
      exact hupperPrimary.contDiffAt
    upperOpposite_contDiffAt_zero := by
      show ContDiffAt ℝ (0 : WithTop ℕ∞) upperOpposite 0
      exact hupperOpposite.contDiffAt
    lower_eq := by
      simpa only [lower, sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator,
        sixNodeTwoFaceCubicGcdFourLineOppositeGenerator] using hlowerEq
    upper_eq := by
      simpa only [upper, sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator,
        sixNodeTwoFaceCubicGcdFourLineOppositeGenerator] using hupperEq }
  exact ⟨{
    data := coeff
    lowerPrimary_analyticAt := hlowerPrimary
    lowerOpposite_analyticAt := hlowerOpposite
    upperPrimary_analyticAt := hupperPrimary
    upperOpposite_analyticAt := hupperOpposite }⟩

namespace AnalyticTwoFaceFourLineCurrentNormalCoefficientData

variable {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
variable {d : SixNodeCubicGcdSplitRootData
  (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base) r₀ r₁ r₂}
variable {hlam : Function.Injective lam} {hgb : gamma ≠ beta}
variable {hgp : gamma ≠ pivot} {hbp : beta ≠ pivot}
variable {hbaseGamma : base gamma = 0} {hbaseBeta : base beta = 0}
variable {hsum : ∑ i : Fin 6, base i = 1}
variable {hdet : (finiteMomentGram 3 lam base).det ≠ 0}
variable {henergy : threeStepWeightEnergy lam base ≠ 0}
variable {hfixed : sixNodeCanonicalCubic lam base *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
    sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}

/-- Analytic inverse matrix expressing the two four-line generators in the
two current normals. -/
theorem exists_reverse_generator_change
    (coeff : AnalyticTwoFaceFourLineCurrentNormalCoefficientData d
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
    (hcoeff : coeff.data.determinant 0 ≠ 0) :
    ∃ primaryLower primaryUpper oppositeLower oppositeUpper :
        SixNodeCubicGcdFourLineSource → ℝ,
      AnalyticAt ℝ primaryLower 0 ∧ AnalyticAt ℝ primaryUpper 0 ∧
      AnalyticAt ℝ oppositeLower 0 ∧ AnalyticAt ℝ oppositeUpper 0 ∧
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
  let determinant := coeff.data.determinant
  have hdetA : AnalyticAt ℝ determinant 0 :=
    (coeff.lowerPrimary_analyticAt.mul coeff.upperOpposite_analyticAt).sub
      (coeff.lowerOpposite_analyticAt.mul coeff.upperPrimary_analyticAt)
  let primaryLower := fun x ↦ coeff.data.upperOpposite x / determinant x
  let primaryUpper := fun x ↦ -coeff.data.lowerOpposite x / determinant x
  let oppositeLower := fun x ↦ -coeff.data.upperPrimary x / determinant x
  let oppositeUpper := fun x ↦ coeff.data.lowerPrimary x / determinant x
  have hpL : AnalyticAt ℝ primaryLower 0 :=
    coeff.upperOpposite_analyticAt.div hdetA hcoeff
  have hpU : AnalyticAt ℝ primaryUpper 0 :=
    coeff.lowerOpposite_analyticAt.neg.div hdetA hcoeff
  have hoL : AnalyticAt ℝ oppositeLower 0 :=
    coeff.upperPrimary_analyticAt.neg.div hdetA hcoeff
  have hoU : AnalyticAt ℝ oppositeUpper 0 :=
    coeff.lowerPrimary_analyticAt.div hdetA hcoeff
  have hdetEvent : ∀ᶠ x in nhds 0, determinant x ≠ 0 :=
    hdetA.continuousAt.tendsto.eventually (eventually_ne_nhds hcoeff)
  refine ⟨primaryLower, primaryUpper, oppositeLower, oppositeUpper,
    hpL, hpU, hoL, hoU, ?_, ?_⟩
  · filter_upwards [coeff.data.lower_eq, coeff.data.upper_eq, hdetEvent]
      with x hlower hupper hdetx
    simp only [sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator,
      sixNodeTwoFaceCubicGcdFourLineOppositeGenerator] at hlower hupper ⊢
    have hdetx' : coeff.data.lowerPrimary x * coeff.data.upperOpposite x -
        coeff.data.lowerOpposite x * coeff.data.upperPrimary x ≠ 0 := by
      simpa only [determinant,
        TwoFaceFourLineCurrentNormalCoefficientData.determinant] using hdetx
    have hdetxComm :
        coeff.data.upperOpposite x * coeff.data.lowerPrimary x -
            coeff.data.lowerOpposite x * coeff.data.upperPrimary x ≠ 0 := by
      rw [mul_comm (coeff.data.upperOpposite x) (coeff.data.lowerPrimary x)]
      exact hdetx'
    rw [hlower, hupper]
    dsimp only [primaryLower, primaryUpper, determinant]
    rw [show coeff.data.determinant x =
      coeff.data.lowerPrimary x * coeff.data.upperOpposite x -
        coeff.data.lowerOpposite x * coeff.data.upperPrimary x by rfl]
    calc
      (x.2 - x.1.1.2 - x.1.2) * x.2 =
          ((x.2 - x.1.1.2 - x.1.2) * x.2) * 1 := by ring
      _ = ((x.2 - x.1.1.2 - x.1.2) * x.2) *
          ((coeff.data.upperOpposite x * coeff.data.lowerPrimary x -
              coeff.data.lowerOpposite x * coeff.data.upperPrimary x) *
            (coeff.data.upperOpposite x * coeff.data.lowerPrimary x -
              coeff.data.lowerOpposite x * coeff.data.upperPrimary x)⁻¹) := by
        rw [mul_inv_cancel₀ hdetxComm]
      _ = _ := by ring
  · filter_upwards [coeff.data.lower_eq, coeff.data.upper_eq, hdetEvent]
      with x hlower hupper hdetx
    simp only [sixNodeTwoFaceCubicGcdFourLinePrimaryGenerator,
      sixNodeTwoFaceCubicGcdFourLineOppositeGenerator] at hlower hupper ⊢
    have hdetx' : coeff.data.lowerPrimary x * coeff.data.upperOpposite x -
        coeff.data.lowerOpposite x * coeff.data.upperPrimary x ≠ 0 := by
      simpa only [determinant,
        TwoFaceFourLineCurrentNormalCoefficientData.determinant] using hdetx
    have hdetxComm :
        -(coeff.data.upperPrimary x * coeff.data.lowerOpposite x) +
            coeff.data.lowerPrimary x * coeff.data.upperOpposite x ≠ 0 := by
      have heq :
          -(coeff.data.upperPrimary x * coeff.data.lowerOpposite x) +
              coeff.data.lowerPrimary x * coeff.data.upperOpposite x =
            coeff.data.lowerPrimary x * coeff.data.upperOpposite x -
              coeff.data.lowerOpposite x * coeff.data.upperPrimary x := by
        ring
      rw [heq]
      exact hdetx'
    rw [hlower, hupper]
    dsimp only [oppositeLower, oppositeUpper, determinant]
    rw [show coeff.data.determinant x =
      coeff.data.lowerPrimary x * coeff.data.upperOpposite x -
        coeff.data.lowerOpposite x * coeff.data.upperPrimary x by rfl]
    calc
      x.1.1.2 * x.1.2 = (x.1.1.2 * x.1.2) * 1 := by ring
      _ = (x.1.1.2 * x.1.2) *
          ((-(coeff.data.upperPrimary x * coeff.data.lowerOpposite x) +
              coeff.data.lowerPrimary x * coeff.data.upperOpposite x) *
            (-(coeff.data.upperPrimary x * coeff.data.lowerOpposite x) +
              coeff.data.lowerPrimary x * coeff.data.upperOpposite x)⁻¹) := by
        rw [mul_inv_cancel₀ hdetxComm]
      _ = _ := by ring

end AnalyticTwoFaceFourLineCurrentNormalCoefficientData

end SixNodeCubicGcdSplitRootData

end

end ProofProject
