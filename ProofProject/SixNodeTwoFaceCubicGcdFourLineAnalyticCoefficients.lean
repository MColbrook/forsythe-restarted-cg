module

public import ProofProject.SixNodeTwoFaceCubicGcdFourLineAnalyticChart
public import ProofProject.SixNodeTwoFaceCubicGcdFourLineCoefficientSquare

@[expose] public section


/-!
# Analytic coefficients in the signed two-face four-line chart

The finite-order four-line division module proves continuous square
decompositions for the two affine-normal coefficient increments and the two
corrected quadratic coefficient increments. This module gives
that the four functions being divided are themselves real analytic in the
signed cubic-root chart. Thus the remaining promotion to the analytic
local ring is purely the analytic complete-intersection division theorem; no
chart-regularity premise remains.
-/

namespace ProofProject

noncomputable section

open Polynomial

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- The pulled-back affine factor-normal coefficient increment is analytic. -/
theorem twoFaceFourLineFactorNormalCoefficientIncrement_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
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
    (j : Fin 2) :
    AnalyticAt ℝ
      (d.twoFaceFourLineFactorNormalCoefficientIncrement
        lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hdetNext henergyNext hfixed j) 0 := by
  let chart := d.twoFaceLowerRawFourLineChart
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let outer := fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦
    sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
          lam base gamma beta pivot j p -
      sixNodeSignedEndpointLowerRawFactorNormalCoefficient
        lam base gamma beta pivot j p
  have houter : AnalyticAt ℝ outer 0 :=
    (analyticAt_sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed j).sub
      (analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
        (pivot := pivot) hlam hdet henergy hdetNext j)
  have hchart : AnalyticAt ℝ chart 0 :=
    d.twoFaceLowerRawFourLineChart_analyticAt
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hchart0 : chart 0 = 0 := by
    exact d.twoFaceLowerRawFourLineChart_zero
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have houterAt : AnalyticAt ℝ outer (chart 0) := by
    rw [hchart0]
    exact houter
  change AnalyticAt ℝ (outer ∘ chart) 0
  exact houterAt.comp hchart

/-- The pulled-back current-energy corrected quadratic coefficient is
analytic. -/
theorem twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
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
    (horder : lam gamma < lam beta) (j : Fin 2) :
    AnalyticAt ℝ
      (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
        lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hdetNext henergyNext hfixed j) 0 := by
  let chart := d.twoFaceLowerRawFourLineChart
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let outer := fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦
    sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
      lam base gamma beta pivot p j
  have houter : AnalyticAt ℝ outer 0 :=
    analyticAt_pi_iff.mp
      (analyticAt_sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hfixed horder) j
  have hchart : AnalyticAt ℝ chart 0 :=
    d.twoFaceLowerRawFourLineChart_analyticAt
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hchart0 : chart 0 = 0 := by
    exact d.twoFaceLowerRawFourLineChart_zero
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have houterAt : AnalyticAt ℝ outer (chart 0) := by
    rw [hchart0]
    exact houter
  change AnalyticAt ℝ (outer ∘ chart) 0
  exact houterAt.comp hchart

end SixNodeCubicGcdSplitRootData

end

end ProofProject
