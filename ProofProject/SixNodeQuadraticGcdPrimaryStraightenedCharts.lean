module

public import ProofProject.SixNodeQuadraticGcdAllocationSignedAxes
public import ProofProject.PrimaryNormalStraightening
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRankOneConormal
public import ProofProject.SixNodeSignedSourceIntrinsicSquareJetAdapter

@[expose] public section


/-!
# Primary-straightened charts on the proper quadratic-gcd stratum

The same and mixed allocation sheets fill the two crossed cubic axes.  This
module uses them to replace the remaining simple-root coordinate by the
actual primary factor normal, simultaneously in the lower and reflected
upper orderings.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

namespace SixNodeQuadraticGcdSplitRootData

variable {r₀ r₁ a b : ℝ}

/-- The two primary-straightened local charts produced by one split
quadratic-gcd allocation. -/
theorem nonempty_primaryStraightenedCharts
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
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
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
    Nonempty (
      (PrimaryStraightenedCrossingAxesData
        (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot)
        (sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot) 0
        (fun p : TwoAmplitudeParameter ↦
          lowerRawCurveOfParameterizedSource
            (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum p))
        (fun p : TwoAmplitudeParameter ↦
          lowerRawCurveOfParameterizedSource
            (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum p))) ×
      (PrimaryStraightenedCrossingAxesData
        (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot)
        (sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot) 0
        (fun p : TwoAmplitudeParameter ↦
          upperRawCurveOfParameterizedSource
            (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum ((p.1.2, p.1.1), p.2)))
        (fun p : TwoAmplitudeParameter ↦
          upperRawCurveOfParameterizedSource
            (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum ((p.1.2, p.1.1), p.2))))) := by
  have hPzeroMixed : sixNodeQuadraticGcdMixedLeft (d.root 0) =
      sixNodeCanonicalCubic lam base := by
    rw [d.mixedLeft_zero, ← d.sameLeft_zero]
    exact hPzero
  have hQzeroMixed : sixNodeQuadraticGcdMixedRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [d.mixedRight_zero, ← d.sameRight_zero]
    exact hQzero
  have hsame := d.eventually_rawCrossedAxesAndNormals_sameTwoAmplitude
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
      hdet henergy hdetNext hfixed hPzero hQzero
  have hmixed := d.eventually_rawCrossedAxesAndNormals_mixedTwoAmplitude
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
      hdet henergy hdetNext hfixed hPzeroMixed hQzeroMixed
  have hsameT := d.tendsto_rawCurves_sameTwoAmplitude
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed hQzero
  have hmixedT := d.tendsto_rawCurves_mixedTwoAmplitude
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed hQzeroMixed
  have hnormalZero := sixNodeSignedEndpointRawMovingNormals_origin_eq_zero
    (pivot := pivot) hlam hdet henergy hfixed hgb hbaseGamma hbaseBeta
  have hprimaryRank :=
    sixNodeSignedEndpointRawPrimaryHorizontal_fderiv_ne_of_quadratic_gcd
      hlam hgb hgp hbp horder hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext hfixed hG hA hB hPA hQB hcoprime
  have hlowerPrimarySmooth : ContDiffAt ℝ 8
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0 := by
    exact (analyticAt_sixNodeSignedEndpointLowerRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).contDiffAt
  have hupperPrimarySmooth : ContDiffAt ℝ 8
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0 := by
    exact (analyticAt_sixNodeSignedEndpointUpperRawPrimaryNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).contDiffAt
  have hlowerPrimaryDeriv : fderiv ℝ
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0 ≠ 0 := by
    intro hzero
    apply hprimaryRank.1
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_horizontalFace_apply
      (hlowerPrimarySmooth.differentiableAt (by norm_num))]
    change (fderiv ℝ (sixNodeSignedEndpointLowerRawPrimaryNormal
      lam base gamma beta pivot)
        (0 : SixNodeQuadraticGcdRawSource gamma beta)) (v, 0) = 0
    have happ := congrArg (fun L ↦ L (v, (0 : ℝ))) hzero
    simpa only [zero_apply] using happ
  have hupperPrimaryDeriv : fderiv ℝ
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0 ≠ 0 := by
    intro hzero
    apply hprimaryRank.2
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_horizontalFace_apply
      (hupperPrimarySmooth.differentiableAt (by norm_num))]
    change (fderiv ℝ (sixNodeSignedEndpointUpperRawPrimaryNormal
      lam base gamma beta pivot)
        (0 : SixNodeQuadraticGcdRawSource gamma beta)) (v, 0) = 0
    have happ := congrArg (fun L ↦ L (v, (0 : ℝ))) hzero
    simpa only [zero_apply] using happ
  have hlowerCurveV : ∀ᶠ p : TwoAmplitudeParameter in nhds 0,
      d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
          (lowerRawCurveOfParameterizedSource
            (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum p)) = ((p, 0), 0) ∧
        sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot
          (lowerRawCurveOfParameterizedSource
            (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum p)) = 0 := by
    filter_upwards [hsame] with p hp
    exact ⟨hp.1, hp.2.1⟩
  have hlowerCurveU : ∀ᶠ p : TwoAmplitudeParameter in nhds 0,
      d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
          (lowerRawCurveOfParameterizedSource
            (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum p)) = (((p.1, 0), p.2), 0) ∧
        sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot
          (lowerRawCurveOfParameterizedSource
            (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum p)) = 0 := by
    filter_upwards [hmixed] with p hp
    exact ⟨hp.1, hp.2.1⟩
  obtain ⟨lowerData⟩ := nonempty_primaryStraightenedCrossingAxesData
    (d.lowerRawCrossedPreChart_contDiffAt hr₀r₁ hr₀a hr₁a
      (gamma := gamma) (beta := beta) (pivot := pivot) hlam hdet)
    (d.hasFDerivAt_lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
      hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed)
    (d.lowerRawCrossedPreChart_zero hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot)
    hlowerPrimarySmooth hnormalZero.1 hlowerPrimaryDeriv
    hsameT.1 hmixedT.1 hlowerCurveV hlowerCurveU
  let swap : TwoAmplitudeParameter → TwoAmplitudeParameter :=
    fun p ↦ ((p.1.2, p.1.1), p.2)
  have hswapT : Tendsto swap (nhds 0) (nhds 0) := by
    have hc : ContinuousAt swap 0 := by
      dsimp only [swap]
      fun_prop
    have hzero : swap 0 = 0 := by rfl
    rw [← hzero]
    exact hc
  have hupperSameT : Tendsto
      (fun p : TwoAmplitudeParameter ↦
        upperRawCurveOfParameterizedSource
          (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
            hgb hgp hbp hsum (swap p))) (nhds 0) (nhds 0) :=
    hsameT.2.comp hswapT
  have hupperMixedT : Tendsto
      (fun p : TwoAmplitudeParameter ↦
        upperRawCurveOfParameterizedSource
          (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
            hgb hgp hbp hsum (swap p))) (nhds 0) (nhds 0) :=
    hmixedT.2.comp hswapT
  have hsameSwap := hswapT.eventually hsame
  have hmixedSwap := hswapT.eventually hmixed
  have hupperCurveV : ∀ᶠ p : TwoAmplitudeParameter in nhds 0,
      d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
          (upperRawCurveOfParameterizedSource
            (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum (swap p))) = ((p, 0), 0) ∧
        sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot
          (upperRawCurveOfParameterizedSource
            (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum (swap p))) = 0 := by
    filter_upwards [hsameSwap] with p hp
    dsimp only [swap] at hp ⊢
    exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
  have hupperCurveU : ∀ᶠ p : TwoAmplitudeParameter in nhds 0,
      d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
          (upperRawCurveOfParameterizedSource
            (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum (swap p))) = (((p.1, 0), p.2), 0) ∧
        sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot
          (upperRawCurveOfParameterizedSource
            (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum (swap p))) = 0 := by
    filter_upwards [hmixedSwap] with p hp
    dsimp only [swap] at hp ⊢
    exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
  obtain ⟨upperData⟩ := nonempty_primaryStraightenedCrossingAxesData
    (d.upperRawCrossedPreChart_contDiffAt hr₀r₁ hr₀a hr₁a
      (gamma := gamma) (beta := beta) (pivot := pivot) hlam hdet)
    (d.hasFDerivAt_upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
      hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed)
    (d.upperRawCrossedPreChart_zero hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot)
    hupperPrimarySmooth hnormalZero.2.2.1 hupperPrimaryDeriv
    hupperSameT hupperMixedT hupperCurveV hupperCurveU
  exact ⟨lowerData, upperData⟩

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
