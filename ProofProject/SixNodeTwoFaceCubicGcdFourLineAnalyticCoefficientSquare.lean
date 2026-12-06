module

public import ProofProject.AnalyticFourLineSquareDivision
public import ProofProject.SixNodeTwoFaceCubicGcdFourLineAnalyticCoefficients

@[expose] public section


/-!
# Analytic four-line squares for the two-face coefficients

The source coefficient functions are analytic, and their full first jets
vanish on all four allocation lines. Analytic four-line square division
therefore gives coefficientwise membership in
`((b-c-d)*b,c*d)^2`, retaining analytic quotient germs.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 6000000

/-- An analytic coordinatewise square decomposition in the two four-line
generators `((b-c-d)*b,c*d)`. -/
structure AnalyticFourLinePairCoefficientSquareData
    (f : Fin 2 → SixNodeCubicGcdFourLineSource → ℝ) where
  quad : Fin 2 → SixNodeCubicGcdFourLineSource → ℝ
  cross : Fin 2 → SixNodeCubicGcdFourLineSource → ℝ
  opposite : Fin 2 → SixNodeCubicGcdFourLineSource → ℝ
  quad_analyticAt : ∀ j, AnalyticAt ℝ (quad j) 0
  cross_analyticAt : ∀ j, AnalyticAt ℝ (cross j) 0
  opposite_analyticAt : ∀ j, AnalyticAt ℝ (opposite j) 0
  square : ∀ j, ∀ᶠ x in nhds 0,
    f j x =
      ((x.2 - x.1.1.2 - x.1.2) * x.2) ^ 2 * quad j x +
      ((x.2 - x.1.1.2 - x.1.2) * x.2) *
          (x.1.1.2 * x.1.2) * cross j x +
      (x.1.1.2 * x.1.2) ^ 2 * opposite j x

/-- Apply analytic all-four-line square division to both scalar entries. -/
theorem nonempty_analyticFourLinePairCoefficientSquareData_of_zeroJets
    {f : Fin 2 → SixNodeCubicGcdFourLineSource → ℝ}
    (hanalytic : ∀ j, AnalyticAt ℝ (f j) 0)
    (hjets : ∀ j, FourLineAllBranchZeroJetData (f j)) :
    Nonempty (AnalyticFourLinePairCoefficientSquareData f) := by
  have hexists : ∀ j : Fin 2,
      ∃ quad cross opposite : SixNodeCubicGcdFourLineSource → ℝ,
        AnalyticAt ℝ quad 0 ∧
        AnalyticAt ℝ cross 0 ∧
        AnalyticAt ℝ opposite 0 ∧
        ∀ᶠ x in nhds 0,
          f j x =
            ((x.2 - x.1.1.2 - x.1.2) * x.2) ^ 2 * quad x +
            ((x.2 - x.1.1.2 - x.1.2) * x.2) *
                (x.1.1.2 * x.1.2) * cross x +
            (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
    intro j
    let h := hjets j
    exact exists_analyticAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
      (P := Fin 2 → ℝ) (hanalytic j)
        h.valueAD h.linearAD h.valueAC h.linearAC
        h.valueBD h.linearBD h.valueBC h.linearBC
  choose quad cross opposite hquad hcross hopposite hsquare using hexists
  exact ⟨{
    quad := quad
    cross := cross
    opposite := opposite
    quad_analyticAt := hquad
    cross_analyticAt := hcross
    opposite_analyticAt := hopposite
    square := hsquare }⟩

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

/-- The two affine-normal increments and the two current-energy-corrected
quadratic increments all admit analytic four-line square decompositions. -/
theorem nonempty_twoFaceIdealMembershipFourLineAnalyticCoefficientSquares
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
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
      sixNodeCanonicalCubic lam base)
    (horder : lam gamma < lam beta) :
    Nonempty (AnalyticFourLinePairCoefficientSquareData
        (d.twoFaceFourLineFactorNormalCoefficientIncrement
          lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
            hsum hdet henergy hdetNext henergyNext hfixed)) ∧
      Nonempty (AnalyticFourLinePairCoefficientSquareData
        (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
            hsum hdet henergy hdetNext henergyNext hfixed)) := by
  have hfactorJets := d.twoFaceIdealMembershipFourLineFactorCoefficientZeroJets
    hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy
      hdetNext henergyNext hfixed hPzero hself
  have hcorrectedJets :=
    d.twoFaceIdealMembershipFourLineCorrectedQuadraticCoefficientZeroJets
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed horder hPzero hself
  constructor
  · exact nonempty_analyticFourLinePairCoefficientSquareData_of_zeroJets
      (fun j ↦ d.twoFaceFourLineFactorNormalCoefficientIncrement_analyticAt
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
          hdetNext henergyNext hfixed j)
      hfactorJets
  · exact nonempty_analyticFourLinePairCoefficientSquareData_of_zeroJets
      (fun j ↦
        d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement_analyticAt
          hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
            hdetNext henergyNext hfixed horder j)
      hcorrectedJets

end SixNodeCubicGcdSplitRootData

end

end ProofProject
