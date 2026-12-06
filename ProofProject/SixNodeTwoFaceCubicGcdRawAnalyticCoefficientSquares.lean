module

public import ProofProject.SixNodeTwoFaceCubicGcdFourLineAnalyticCoefficientSquare
public import ProofProject.SixNodeTwoFaceCubicGcdAnalyticGeneratorChange
public import ProofProject.AnalyticPairSquareGeneratorChange
public import ProofProject.AnalyticPairSquareChartTransport
public import ProofProject.SixNodeTwoFaceCubicGcdFourLineAnalyticInverse
public import ProofProject.SixNodeTwoFaceCubicGcdColonActual
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnIntrinsicIdeal
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnIdealMembershipPointwiseGermAdapter

@[expose] public section


/-!
# Raw analytic coefficient squares on the two-face cubic-gcd stratum

This module transports the four analytic source squares through the actual
invertible current-normal generator change and then through the analytic
local inverse of the raw four-line chart. The final statements are exactly
the two coefficient-square fields consumed by the completion closure structure.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 9000000

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem analyticPairSquareMembershipAt_of_explicit
    {f z s quad cross opposite : E → ℝ} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) (hz : AnalyticAt ℝ z x₀)
    (hs : AnalyticAt ℝ s x₀)
    (hquad : AnalyticAt ℝ quad x₀)
    (hcross : AnalyticAt ℝ cross x₀)
    (hopposite : AnalyticAt ℝ opposite x₀)
    (hdecomp : ∀ᶠ x in nhds x₀,
      f x = z x ^ 2 * quad x + z x * s x * cross x +
        s x ^ 2 * opposite x) :
    AnalyticPairSquareMembershipAt f z s x₀ := by
  refine ⟨hf, hz, hs, ?_⟩
  rw [mem_span_pair_sq_iff]
  refine ⟨analyticGermOfFun x₀ quad hquad,
    analyticGermOfFun x₀ cross hcross,
    analyticGermOfFun x₀ opposite hopposite, ?_⟩
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [hdecomp] with x hx
  simpa only [analyticGermOfFun_coe, Filter.Germ.coe_pow,
    Filter.Germ.coe_mul, Filter.Germ.coe_add, Function.comp_apply] using hx

namespace SixNodeCubicGcdSplitRootData

variable {r₀ r₁ r₂ : ℝ}

/-- All four scalar coefficient increments belong to the square of
the raw affine-factor coefficient ideal. -/
theorem twoFaceIdealMembershipRawAnalyticCoefficientSquares_actual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam) (hgb : gamma ≠ beta)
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
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (horder : lam gamma < lam beta) :
    (∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hord.injective hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hord.injective hdet henergy hdetNext) ^ 2) ∧
      (∀ j : Fin 2,
        sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
              (gamma := gamma) (beta := beta) (pivot := pivot)
                hord.injective hdet henergy hdetNext henergyNext hfixed j +
          sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
            (pivot := pivot) hord.injective hdet henergy hdetNext j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hord.injective hdet henergy hdetNext) ^ 2) := by
  let factor : Fin 2 → SixNodeCubicGcdFourLineSource → ℝ :=
    d.twoFaceFourLineFactorNormalCoefficientIncrement
      lam base gamma beta pivot hord.injective hgb hgp hbp
        hbaseGamma hbaseBeta hsum hdet henergy hdetNext henergyNext hfixed
  let corrected : Fin 2 → SixNodeCubicGcdFourLineSource → ℝ :=
    d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
      lam base gamma beta pivot hord.injective hgb hgp hbp
        hbaseGamma hbaseBeta hsum hdet henergy hdetNext henergyNext hfixed
  let z : SixNodeCubicGcdFourLineSource → ℝ :=
    d.twoFaceFourLineCurrentLowerNormal lam base gamma beta pivot
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let s : SixNodeCubicGcdFourLineSource → ℝ :=
    d.twoFaceFourLineCurrentUpperNormal lam base gamma beta pivot
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  obtain ⟨⟨factorSquare⟩, ⟨correctedSquare⟩⟩ :=
    d.nonempty_twoFaceIdealMembershipFourLineAnalyticCoefficientSquares
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext hfixed hPzero hself horder
  obtain ⟨coeff, hcoeff⟩ :=
    d.nonempty_analyticTwoFaceFourLineCurrentNormalCoefficientData_determinant_actual
      hord hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet
        henergy hdetNext henergyNext hfixed hself hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  obtain ⟨primaryLower, primaryUpper, oppositeLower, oppositeUpper,
      hprimaryLower, hprimaryUpper, hoppositeLower, hoppositeUpper,
      hprimaryEq, hoppositeEq⟩ :=
    coeff.exists_reverse_generator_change hcoeff
  have hz : AnalyticAt ℝ z 0 := by
    let chart := d.twoFaceFourLineChart
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
    have hchart : AnalyticAt ℝ chart 0 :=
      d.twoFaceFourLineChart_analyticAt
        hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
    have hchart0 : chart 0 =
        sixNodeSignedEndpointWeightChartOrigin gamma beta :=
      d.twoFaceFourLineChart_zero
        hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
    have hout := analyticAt_sixNodeSignedEndpointCurrentLowerMovingNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
    have houtAt : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentLowerMovingNormal
          lam base gamma beta pivot) (chart 0) := by
      rw [hchart0]
      exact hout
    change AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot ∘ chart) 0
    exact houtAt.comp hchart
  have hs : AnalyticAt ℝ s 0 := by
    let chart := d.twoFaceFourLineChart
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
    have hchart : AnalyticAt ℝ chart 0 :=
      d.twoFaceFourLineChart_analyticAt
        hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
    have hchart0 : chart 0 =
        sixNodeSignedEndpointWeightChartOrigin gamma beta :=
      d.twoFaceFourLineChart_zero
        hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
    have hout := analyticAt_sixNodeSignedEndpointCurrentUpperMovingNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
    have houtAt : AnalyticAt ℝ
        (sixNodeSignedEndpointCurrentUpperMovingNormal
          lam base gamma beta pivot) (chart 0) := by
      rw [hchart0]
      exact hout
    change AnalyticAt ℝ
      (sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot ∘ chart) 0
    exact houtAt.comp hchart
  have promote {f : Fin 2 → SixNodeCubicGcdFourLineSource → ℝ}
      (square : AnalyticFourLinePairCoefficientSquareData f)
      (hf : ∀ j, AnalyticAt ℝ (f j) 0) :
      ∀ j, AnalyticPairSquareMembershipAt (f j) z s 0 := by
    intro j
    obtain ⟨quad, cross, opposite, hquad, hcross, hopposite, hdecomp⟩ :=
      exists_analyticAt_pair_sq_decomposition_of_reverse_generator_change
        (square.quad_analyticAt j) (square.cross_analyticAt j)
          (square.opposite_analyticAt j)
          hprimaryLower hprimaryUpper hoppositeLower hoppositeUpper
          (square.square j) hprimaryEq hoppositeEq
    exact analyticPairSquareMembershipAt_of_explicit
      (hf j) hz hs hquad hcross hopposite hdecomp
  have hfactorSource : ∀ j,
      AnalyticPairSquareMembershipAt (factor j) z s 0 := by
    apply promote factorSquare
    intro j
    exact d.twoFaceFourLineFactorNormalCoefficientIncrement_analyticAt
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
        hdetNext henergyNext hfixed j
  have hcorrectedSource : ∀ j,
      AnalyticPairSquareMembershipAt (corrected j) z s 0 := by
    apply promote correctedSquare
    intro j
    exact d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement_analyticAt
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
        hdetNext henergyNext hfixed horder j
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let phi : SixNodeCubicGcdFourLineSource → Raw :=
    d.twoFaceLowerRawFourLineChart
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let psi : Raw → SixNodeCubicGcdFourLineSource :=
    d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
      hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let zRaw : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawPrimaryNormal lam base gamma beta pivot
  let sRaw : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawOppositeNormal lam base gamma beta pivot
  have hpsi : AnalyticAt ℝ psi 0 := by
    exact d.twoFaceLowerRawFourLineChartInverse_analyticAt
      hr₀r₁ hr₀r₂ hr₁r₂ hord.injective hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hfixed
  have hpsi0 : psi 0 = 0 := by
    exact d.twoFaceLowerRawFourLineChartInverse_zero
      hr₀r₁ hr₀r₂ hr₁r₂ hord.injective hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hfixed
  have hright : ∀ᶠ p : Raw in nhds 0, phi (psi p) = p := by
    exact d.eventually_twoFaceLowerRawFourLineChart_rightInverse
      hr₀r₁ hr₀r₂ hr₁r₂ hord.injective hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hfixed
  have hzRaw : AnalyticAt ℝ zRaw 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hsRaw : AnalyticAt ℝ sRaw 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have rawFactor (j : Fin 2) : AnalyticPairSquareMembershipAt
      (fun p : Raw ↦
        sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
              lam base gamma beta pivot j p -
          sixNodeSignedEndpointLowerRawFactorNormalCoefficient
            lam base gamma beta pivot j p)
      zRaw sRaw 0 := by
    let fRaw : Raw → ℝ := fun p ↦
      sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
            lam base gamma beta pivot j p -
        sixNodeSignedEndpointLowerRawFactorNormalCoefficient
          lam base gamma beta pivot j p
    have hfRaw : AnalyticAt ℝ fRaw 0 :=
      (analyticAt_sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
          (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
            hfixed j).sub
        (analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
          (pivot := pivot) hord.injective hdet henergy hdetNext j)
    have hsource : AnalyticPairSquareMembershipAt
        (fRaw ∘ phi) (zRaw ∘ phi) (sRaw ∘ phi) 0 := by
      change AnalyticPairSquareMembershipAt (factor j) z s 0
      exact hfactorSource j
    exact hsource.of_analyticLocalRightInverse hpsi hpsi0 hright
      hfRaw hzRaw hsRaw
  have rawCorrected (j : Fin 2) : AnalyticPairSquareMembershipAt
      (fun p : Raw ↦
        sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot p j)
      zRaw sRaw 0 := by
    let fRaw : Raw → ℝ := fun p ↦
      sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
        lam base gamma beta pivot p j
    have hfRaw : AnalyticAt ℝ fRaw 0 :=
      analyticAt_pi_iff.mp
        (analyticAt_sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
          (pivot := pivot) hord.injective hgb hbaseGamma hbaseBeta hdet
            henergy hdetNext henergyNext hfixed horder) j
    have hsource : AnalyticPairSquareMembershipAt
        (fRaw ∘ phi) (zRaw ∘ phi) (sRaw ∘ phi) 0 := by
      change AnalyticPairSquareMembershipAt (corrected j) z s 0
      exact hcorrectedSource j
    exact hsource.of_analyticLocalRightInverse hpsi hpsi0 hright
      hfRaw hzRaw hsRaw
  have hideal :=
    sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal_eq_factorNormalCoefficientIdeal
      (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta horder
  constructor
  · intro j
    rcases rawFactor j with ⟨hfRaw, hzRaw', hsRaw', hmem⟩
    have hmem' : analyticGermOfFun 0
          (fun p : Raw ↦
            sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
                  lam base gamma beta pivot j p -
              sixNodeSignedEndpointLowerRawFactorNormalCoefficient
                lam base gamma beta pivot j p) hfRaw ∈
        (sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal
          (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
            hgb hbaseGamma hbaseBeta) ^ 2 := by
      simpa only [sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal,
        zRaw, sRaw] using hmem
    rw [hideal] at hmem'
    have hgerm :=
      analyticGermOf_lowerRawFactorNormalCoefficientIncrement_eq
        (gamma := gamma) (beta := beta) (pivot := pivot)
          hord.injective hdet henergy hdetNext henergyNext hfixed j
    simpa only using (show _ from hgerm ▸ hmem')
  · intro j
    rcases rawCorrected j with ⟨hfRaw, hzRaw', hsRaw', hmem⟩
    have hmem' : analyticGermOfFun 0
          (fun p : Raw ↦
            sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
              lam base gamma beta pivot p j) hfRaw ∈
        (sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal
          (pivot := pivot) hord.injective hdet henergy hdetNext henergyNext
            hgb hbaseGamma hbaseBeta) ^ 2 := by
      simpa only [sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal,
        zRaw, sRaw] using hmem
    rw [hideal] at hmem'
    have hgerm :=
      analyticGermOf_lowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement_eq
        (gamma := gamma) (beta := beta) (pivot := pivot)
          hord.injective hgb hbaseGamma hbaseBeta hdet henergy hdetNext
            henergyNext hfixed horder j
    simpa only using (show _ from hgerm ▸ hmem')

end SixNodeCubicGcdSplitRootData

end

end ProofProject
