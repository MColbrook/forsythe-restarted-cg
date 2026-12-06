module

public import ProofProject.AnalyticHorizontalNormalCrossingPairSquare
public import ProofProject.SixNodeQuadraticGcdAnalyticChartUpgrade
public import ProofProject.SixNodeIdealMembershipRankTwoRawAnalyticCoefficientSquares

@[expose] public section


/-!
# Raw analytic coefficient squares on the proper quadratic-GCD stratum

The crossed-root construction supplies a horizontal normal-crossing chart.
Its analytic upgrade and the collision-safe corner jets put the two factor
increments and the two corrected quadratic increments in the ordinary square
of the actual affine-normal ideal.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 9000000

namespace SixNodeQuadraticGcdSplitRootData

variable {r₀ r₁ a b : ℝ}

/-- Proper quadratic-GCD version of the two analytic coefficient
square assertions in the lower raw endpoint chart. -/
theorem twoFaceIdealMembershipRawAnalyticCoefficientSquares_actual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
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
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    (∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2) ∧
      (∀ j : Fin 2,
        sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
              (gamma := gamma) (beta := beta) (pivot := pivot)
                hlam hdet henergy hdetNext henergyNext hfixed j +
          sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
            (pivot := pivot) hlam hdet henergy hdetNext j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2) := by
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let Chart := SixNodeSignedEndpointWeightChartSpace gamma beta
  let pack : Raw → Chart := sixNodeSignedEndpointLowerRawColonPack
  let lowerZ : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot
  let lowerS : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawOppositeNormal
      lam base gamma beta pivot
  let coeff0 : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot 0
  let coeff1 : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot 1
  let rho : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawCurrentRoot
      lam base gamma beta pivot false
  let sigma : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawCurrentRoot
      lam base gamma beta pivot true

  obtain ⟨lowerData, _upperData⟩ := d.nonempty_primaryStraightenedCharts
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp horder hbaseGamma hbaseBeta
      hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed
      hG hA hB hPA hQB hcoprime hPzero hQzero
  obtain ⟨lowerChart, hlowerChart⟩ :=
    d.exists_lower_horizontalNormalCrossingChartData_with_chart_eq
      hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp horder hbaseGamma hbaseBeta
        hsum hdet henergy hdetNext henergyNext hfixed hPzero hQzero lowerData
  have hlowerChartA : AnalyticAt ℝ lowerChart.chart 0 := by
    rw [hlowerChart]
    exact d.lowerPrimaryStraightenedChart_analyticAt
      hr₀r₁ hr₀a hr₁a hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hlowerZA : AnalyticAt ℝ lowerZ 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta
  have hlowerSA : AnalyticAt ℝ lowerS 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta

  have hnormals :=
    eventually_sixNodeSignedEndpointLowerRawNormals_eq_affineCoefficients
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet henergy hdetNext henergyNext
  have hrhoA : AnalyticAt ℝ rho 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawCurrentRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta false
  have hsigmaA : AnalyticAt ℝ sigma 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawCurrentRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta true
  have hrho0 : rho 0 = lam gamma :=
    sixNodeSignedEndpointCurrentLowerRoot_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hsigma0 : sigma 0 = lam beta :=
    sixNodeSignedEndpointCurrentUpperRoot_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hgapA : AnalyticAt ℝ (fun p : Raw ↦ sigma p - rho p) 0 :=
    hsigmaA.sub hrhoA
  have hgap0 : sigma 0 - rho 0 ≠ 0 := by
    rw [hsigma0, hrho0]
    exact sub_ne_zero.mpr horder.ne'
  have hgap : ∀ᶠ p : Raw in nhds 0, sigma p - rho p ≠ 0 :=
    hgapA.continuousAt.tendsto.eventually (eventually_ne_nhds hgap0)

  have movingCorner
      (V : Chart → (Fin 2 → ℝ))
      (hVcorner : ∀ᶠ q in nhds
          (sixNodeSignedEndpointWeightChartOrigin gamma beta),
        sixNodeExplicitFactorNormal lam
            (sixNodeSignedEndpointWeight base gamma beta pivot q) = 0 →
          V q = 0 ∧ HasFDerivAt V
            (0 : Chart →L[ℝ] (Fin 2 → ℝ)) q)
      (j : Fin 2) :
      ∀ᶠ p : Raw in nhds 0,
        lowerZ p = 0 → lowerS p = 0 →
          V (pack p) j = 0 ∧ HasFDerivAt
            (fun x : Raw ↦ V (pack x) j) (0 : Raw →L[ℝ] ℝ) p := by
    have hc := eventually_lowerRaw_scalar_zeroJet_of_factorNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext
        V hVcorner j
    filter_upwards [hc, hnormals, hgap] with p hp hn hg
    intro hz hs
    have heq0 : coeff0 p + coeff1 p * rho p = 0 := by
      have hz' : sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot p = 0 := by
        simpa only [lowerZ] using hz
      rw [← hn.1, hz']
    have heq1 : coeff0 p + coeff1 p * sigma p = 0 := by
      have hs' : sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot p = 0 := by
        simpa only [lowerS] using hs
      rw [← hn.2, hs']
    have hmul : coeff1 p * (sigma p - rho p) = 0 := by
      linarith
    have hu1 : coeff1 p = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hg
    have hu0 : coeff0 p = 0 := by
      rw [hu1, zero_mul, add_zero] at heq0
      exact heq0
    simpa only [coeff0, coeff1] using hp hu0 hu1

  let factorVector : Chart → (Fin 2 → ℝ) := fun q j ↦
    (sixNodeExplicitFactorNormal lam
        (threeStepWeightReturn lam
          (sixNodeSignedEndpointWeight base gamma beta pivot q))).coeff
          (j : ℕ) -
      (sixNodeExplicitFactorNormal lam
        (sixNodeSignedEndpointWeight base gamma beta pivot q)).coeff (j : ℕ)
  have hfactorWeightCorner :=
    eventually_sixNodeSignedEndpointFactorNormalCoefficientIncrement_cornerJets
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum
          hdet henergy hdetNext henergyNext
  have hfactorCorner (j : Fin 2) : ∀ᶠ p : Raw in nhds 0,
      lowerZ p = 0 → lowerS p = 0 →
        (sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
              lam base gamma beta pivot j p -
          sixNodeSignedEndpointLowerRawFactorNormalCoefficient
            lam base gamma beta pivot j p) = 0 ∧
        HasFDerivAt
          (fun x : Raw ↦
            sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
                  lam base gamma beta pivot j x -
              sixNodeSignedEndpointLowerRawFactorNormalCoefficient
                lam base gamma beta pivot j x)
          (0 : Raw →L[ℝ] ℝ) p := by
    have hraw := movingCorner factorVector hfactorWeightCorner j
    simpa only [lowerZ, lowerS, factorVector, pack,
      sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficient,
      sixNodeSignedEndpointLowerRawColonPack] using hraw

  let correctedVector : Chart → (Fin 2 → ℝ) := fun q ↦
    sixNodeIdealMembershipWeightCorrectedQuadraticCoefficientIncrement lam
      (sixNodeSignedEndpointWeight base gamma beta pivot q)
  have hcorrectedWeightCorner :=
    eventually_sixNodeSignedEndpointIdealMembershipCorrectedQuadraticCoefficientIncrement_cornerJets
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hgb hbaseGamma hbaseBeta horder hsum hdet henergy
          hdetNext henergyNext
  have hcorrectedCorner (j : Fin 2) : ∀ᶠ p : Raw in nhds 0,
      lowerZ p = 0 → lowerS p = 0 →
        sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot p j = 0 ∧
        HasFDerivAt
          (fun x : Raw ↦
            sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
              lam base gamma beta pivot x j)
          (0 : Raw →L[ℝ] ℝ) p := by
    have hraw := movingCorner correctedVector hcorrectedWeightCorner j
    simpa only [lowerZ, lowerS, correctedVector, pack,
      sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement,
      sixNodeIdealMembershipWeightCorrectedQuadraticCoefficientIncrement,
      sixNodeIdealMembershipWeightFactorRemainderCoefficients,
      sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient,
      sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients,
      sixNodeSignedEndpointLowerRawCurrentEnergy,
      sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients,
      sixNodeSignedEndpointLowerRawColonPack, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] using hraw

  have factorMembership (j : Fin 2) : AnalyticPairSquareMembershipAt
      (fun p : Raw ↦
        sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
              lam base gamma beta pivot j p -
          sixNodeSignedEndpointLowerRawFactorNormalCoefficient
            lam base gamma beta pivot j p)
      lowerZ lowerS 0 := by
    apply analyticPairSquareMembershipAt_of_horizontalNormalCrossingChart
      lowerChart hlowerChartA
    · exact
        (analyticAt_sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed j).sub
          (analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
            (pivot := pivot) hlam hdet henergy hdetNext j)
    · exact hlowerZA
    · exact hlowerSA
    · exact hfactorCorner j
  have correctedMembership (j : Fin 2) : AnalyticPairSquareMembershipAt
      (fun p : Raw ↦
        sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot p j)
      lowerZ lowerS 0 := by
    apply analyticPairSquareMembershipAt_of_horizontalNormalCrossingChart
      lowerChart hlowerChartA
    · exact analyticAt_pi_iff.mp
        (analyticAt_sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
          (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
            hdetNext henergyNext hfixed horder) j
    · exact hlowerZA
    · exact hlowerSA
    · exact hcorrectedCorner j

  have hideal :=
    sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal_eq_factorNormalCoefficientIdeal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext
        hgb hbaseGamma hbaseBeta horder
  constructor
  · intro j
    rcases factorMembership j with ⟨hfRaw, hzRaw, hsRaw, hmem⟩
    have hmem' : analyticGermOfFun 0
          (fun p : Raw ↦
            sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
                  lam base gamma beta pivot j p -
              sixNodeSignedEndpointLowerRawFactorNormalCoefficient
                lam base gamma beta pivot j p) hfRaw ∈
        (sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext
            hgb hbaseGamma hbaseBeta) ^ 2 := by
      simpa only [sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal,
        lowerZ, lowerS] using hmem
    rw [hideal] at hmem'
    have hgerm :=
      analyticGermOf_lowerRawFactorNormalCoefficientIncrement_eq
        (gamma := gamma) (beta := beta) (pivot := pivot)
          hlam hdet henergy hdetNext henergyNext hfixed j
    simpa only using (show _ from hgerm ▸ hmem')
  · intro j
    rcases correctedMembership j with ⟨hfRaw, hzRaw, hsRaw, hmem⟩
    have hmem' : analyticGermOfFun 0
          (fun p : Raw ↦
            sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
              lam base gamma beta pivot p j) hfRaw ∈
        (sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext
            hgb hbaseGamma hbaseBeta) ^ 2 := by
      simpa only [sixNodeSignedEndpointLowerRawIntrinsicNormalIdeal,
        lowerZ, lowerS] using hmem
    rw [hideal] at hmem'
    have hgerm :=
      analyticGermOf_lowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement_eq
        (gamma := gamma) (beta := beta) (pivot := pivot)
          hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
            henergyNext hfixed horder j
    simpa only using (show _ from hgerm ▸ hmem')

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
