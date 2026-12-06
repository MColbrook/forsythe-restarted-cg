module

public import ProofProject.SixNodeOneFaceQuadraticGcdAxisCurves
public import ProofProject.SixNodeOneFaceQuadraticGcdRankOneConormal

@[expose] public section


/-!
# Primary-straightened one-face quadratic-gcd charts

The signed same and mixed allocation curves fill the two zero-normal axes
of the preliminary crossed-root chart.  The boundary rank-one conormal
allows either current moving-root normal to replace its last coordinate.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 8000000

namespace SixNodeQuadraticGcdSplitRootData

variable {r₀ r₁ a b : ℝ}

/-- Either current moving-root normal gives a primary-straightened signed
one-face chart, with the same and mixed allocations as its crossing axes. -/
theorem
    nonempty_oneFaceQuadraticGcdPrimaryStraightenedCrossingAxesData
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ} {G A B : Polynomial ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hord : SixNodeStrictOrder lam)
    (hbaseNonneg : ∀ i, 0 ≤ base i)
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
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
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    let origin := sixNodeOneFaceWeightChartOrigin alpha
    let prechart := d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
      hord.injective hap hbaseAlpha hsum hdet henergy hfixed
    let curveV := d.oneFaceSameFreeKCurve
      hord.injective hbaseAlpha hap hsum
    let curveU := d.oneFaceMixedFreeKCurve
      hord.injective hbaseAlpha hap hsum
    Nonempty (PrimaryStraightenedCrossingAxesData
      prechart
        (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
        origin curveV curveU) ∧
    Nonempty (PrimaryStraightenedCrossingAxesData
      prechart
        (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
        origin curveV curveU) := by
  dsimp only
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let prechart := d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
    hord.injective hap hbaseAlpha hsum hdet henergy hfixed
  let prechart' :=
    (d.oneFaceHorizontalPreInverseLinearEquiv hr₀r₁ hr₀a hr₁a
      hord.injective hap hbaseAlpha hsum hdet henergy hfixed).symm
  let preinverse := d.oneFaceHorizontalPreInverse
    hord.injective hap hbaseAlpha hsum hdet henergy hfixed
  let curveV := d.oneFaceSameFreeKCurve
    hord.injective hbaseAlpha hap hsum
  let curveU := d.oneFaceMixedFreeKCurve
    hord.injective hbaseAlpha hap hsum
  have hrs : rho < sigma :=
    hrho.2.trans_lt (hord.2.2.1.trans_le hsigma.1)
  have hpre : ContDiffAt ℝ 8 prechart origin := by
    simpa only [prechart, origin] using
      d.oneFaceHorizontalPreChart_contDiffAt_eight
        hr₀r₁ hr₀a hr₁a hord.injective hap hbaseAlpha hsum
          hdet henergy hfixed
  have hpre' : HasFDerivAt prechart
      (prechart' : SixNodeOneFaceWeightChartSpace alpha →L[ℝ]
        HorizontalNormalCrossingCoord ℝ) origin := by
    simpa only [prechart, prechart', origin] using
      d.hasFDerivAt_oneFaceHorizontalPreChart
        hr₀r₁ hr₀a hr₁a hord.injective hap hbaseAlpha hsum
          hdet henergy hfixed
  have hpre₀ : prechart origin = 0 := by
    simpa only [prechart, origin] using
      d.oneFaceHorizontalPreChart_origin
        hr₀r₁ hr₀a hr₁a hord.injective hap hbaseAlpha hsum
          hdet henergy hfixed
  obtain ⟨hlowerSmooth, hupperSmooth⟩ :=
    analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
        hdetNext henergyNext hK hrs
  have hnormal₀ := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
      hdetNext henergyNext hfixed hK hrs
  have hlower₀ : sixNodeOneFaceCurrentLowerMovingNormal
      lam base alpha pivot origin = 0 := by
    simpa only [origin] using hnormal₀.1
  have hupper₀ : sixNodeOneFaceCurrentUpperMovingNormal
      lam base alpha pivot origin = 0 := by
    simpa only [origin] using hnormal₀.2.1
  obtain ⟨hlowerDeriv, hupperDeriv⟩ :=
    fderiv_sixNodeOneFaceCurrentMovingNormals_ne_of_quadraticGcd
      hord hbaseNonneg hbaseAlpha hap hsum hdet henergy hdetNext
        henergyNext hfixed hK hrho hsigma hG hA hB hPA hQB hcoprime
  have hdenV := d.oneFaceSameAxisDenominator_zero_ne
    (alpha := alpha) hord.injective henergy hfixed hQzero
  have hdenU := d.oneFaceMixedAxisDenominator_zero_ne
    (alpha := alpha) hord.injective henergy hfixed hQzero
  have hcurveVT : Tendsto curveV (nhds 0) (nhds origin) := by
    simpa only [curveV, origin] using d.tendsto_oneFaceSameFreeKCurve
      hord.injective hbaseAlpha hap hsum hdet henergy hfixed hQzero hdenV
  have hcurveUT : Tendsto curveU (nhds 0) (nhds origin) := by
    simpa only [curveU, origin] using d.tendsto_oneFaceMixedFreeKCurve
      hord.injective hbaseAlpha hap hsum hdet henergy hfixed hQzero hdenU
  let axisV : SixNodeOneFaceQuadraticGcdAxisParameter →
      HorizontalNormalCrossingCoord ℝ :=
    fun p ↦ ((p, (0 : ℝ)), (0 : ℝ))
  let axisU : SixNodeOneFaceQuadraticGcdAxisParameter →
      HorizontalNormalCrossingCoord ℝ :=
    fun p ↦ (((p.1, (0 : ℝ)), p.2), (0 : ℝ))
  have haxisV : Tendsto axisV (nhds 0) (nhds 0) := by
    have hc : ContinuousAt axisV 0 := by
      dsimp only [axisV]
      fun_prop
    rw [show (0 : HorizontalNormalCrossingCoord ℝ) = axisV 0 by
      ext <;> simp [axisV]]
    exact hc.tendsto
  have haxisU : Tendsto axisU (nhds 0) (nhds 0) := by
    have hc : ContinuousAt axisU 0 := by
      dsimp only [axisU]
      fun_prop
    rw [show (0 : HorizontalNormalCrossingCoord ℝ) = axisU 0 by
      ext <;> simp [axisU]]
    exact hc.tendsto
  have hpreinverseChart := d.eventually_oneFaceHorizontalPreChart_preInverse
    hr₀r₁ hr₀a hr₁a hord.injective hap hbaseAlpha hsum
      hdet henergy hfixed
  have hpreV := haxisV.eventually hpreinverseChart
  have hpreU := haxisU.eventually hpreinverseChart
  have heqV := d.eventually_oneFaceHorizontalPreInverse_sameAxis_eq_curve
    hord.injective hbaseAlpha hap hsum hdet henergy hdetNext hfixed
      hPzero hQzero
  have heqU := d.eventually_oneFaceHorizontalPreInverse_mixedAxis_eq_curve
    hord.injective hbaseAlpha hap hsum hdet henergy hdetNext hfixed
      hPzero hQzero
  have hnormalV :=
    d.eventually_oneFaceHorizontalPreInverse_sameAxis_normals_zero
      hord.injective hbaseAlpha hap hsum hdet henergy hdetNext hfixed
        hPzero hQzero
  have hnormalU :=
    d.eventually_oneFaceHorizontalPreInverse_mixedAxis_normals_zero
      hord.injective hbaseAlpha hap hsum hdet henergy hdetNext hfixed
        hPzero hQzero
  have hcurveVBoth :
      ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
        prechart (curveV p) = ((p, 0), 0) ∧
          sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
              (curveV p) = 0 ∧
          sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
              (curveV p) = 0 := by
    filter_upwards [hpreV, heqV, hnormalV] with p hp heq hn
    have hp' : prechart (preinverse ((p, 0), 0)) = ((p, 0), 0) := by
      simpa only [axisV, prechart, preinverse] using hp
    have heq' : preinverse ((p, 0), 0) = curveV p := by
      simpa only [preinverse, curveV] using heq
    have hn' :
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
            (preinverse ((p, 0), 0)) = 0 ∧
          sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
            (preinverse ((p, 0), 0)) = 0 := by
      simpa only [preinverse] using hn
    rw [heq'] at hp' hn'
    exact ⟨hp', hn'⟩
  have hcurveUBoth :
      ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
        prechart (curveU p) = (((p.1, 0), p.2), 0) ∧
          sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
              (curveU p) = 0 ∧
          sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
              (curveU p) = 0 := by
    filter_upwards [hpreU, heqU, hnormalU] with p hp heq hn
    have hp' : prechart (preinverse (((p.1, 0), p.2), 0)) =
        (((p.1, 0), p.2), 0) := by
      simpa only [axisU, prechart, preinverse] using hp
    have heq' : preinverse (((p.1, 0), p.2), 0) = curveU p := by
      simpa only [preinverse, curveU] using heq
    have hn' :
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
            (preinverse (((p.1, 0), p.2), 0)) = 0 ∧
          sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
            (preinverse (((p.1, 0), p.2), 0)) = 0 := by
      simpa only [preinverse] using hn
    rw [heq'] at hp' hn'
    exact ⟨hp', hn'⟩
  constructor
  · exact nonempty_primaryStraightenedCrossingAxesData
      hpre hpre' hpre₀ (hlowerSmooth.contDiffAt.of_le
        (show (8 : WithTop ℕ∞) ≤ ⊤ by simp))
        hlower₀ hlowerDeriv hcurveVT hcurveUT
        (by
          filter_upwards [hcurveVBoth] with p hp
          exact ⟨hp.1, hp.2.1⟩)
        (by
          filter_upwards [hcurveUBoth] with p hp
          exact ⟨hp.1, hp.2.1⟩)
  · exact nonempty_primaryStraightenedCrossingAxesData
      hpre hpre' hpre₀ (hupperSmooth.contDiffAt.of_le
        (show (8 : WithTop ℕ∞) ≤ ⊤ by simp))
        hupper₀ hupperDeriv hcurveVT hcurveUT
        (by
          filter_upwards [hcurveVBoth] with p hp
          exact ⟨hp.1, hp.2.2⟩)
        (by
          filter_upwards [hcurveUBoth] with p hp
          exact ⟨hp.1, hp.2.2⟩)

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
