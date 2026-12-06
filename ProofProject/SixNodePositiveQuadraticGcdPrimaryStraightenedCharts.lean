module

public import ProofProject.SixNodePositiveQuadraticGcdAxisCurves

@[expose] public section


/-!
# Primary-straightened positive quadratic-gcd charts

The same and mixed free-quadratic allocation curves supply the two crossing
axes of the positive crossed-root preliminary chart.  The rank-one conormal
lemma makes either moving-root normal a valid last coordinate.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 6000000

theorem sixNodePositiveTangentCurrentNormals_zero_of_positive_fixedSheet
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hbase : ∀ i, 0 < base i)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    sixNodePositiveTangentCurrentLowerNormal lam base 0 = 0 ∧
      sixNodePositiveTangentCurrentUpperNormal lam base 0 = 0 := by
  have hnormalBase :=
    (sixNode_explicit_fixedSheet_base_coordinates hlam hbase hfixed).2.2
  have hnormalCoeff :
      sixNodeExplicitFactorNormalCoefficients lam base = 0 := by
    funext j
    simp [sixNodeExplicitFactorNormalCoefficients, hnormalBase]
  constructor
  · simp [sixNodePositiveTangentCurrentLowerNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentLowerNormal, hnormalCoeff]
  · simp [sixNodePositiveTangentCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentUpperNormal, hnormalCoeff]

namespace SixNodeQuadraticGcdSplitRootData

variable {r₀ r₁ a b : ℝ}

/-- Either moving-root normal can replace the last preliminary coordinate.
The same and mixed allocations remain the exact two crossing axes. -/
theorem
    nonempty_positiveQuadraticGcdPrimaryStraightenedCrossingAxesData
    {lam base : Fin 6 → ℝ} {rho sigma : ℝ}
    {G A B : Polynomial ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hord : SixNodeStrictOrder lam)
    (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    let prechart := d.positiveHorizontalPreChart
      hr₀r₁ hr₀a hr₁a hord.injective hbase hsum hfixed
    let curveV := d.positiveSameFreeKCurve hord.injective hsum
    let curveU := d.positiveMixedFreeKCurve hord.injective hsum
    Nonempty (PrimaryStraightenedCrossingAxesData
      prechart (sixNodePositiveTangentCurrentLowerNormal lam base) 0
        curveV curveU) ∧
    Nonempty (PrimaryStraightenedCrossingAxesData
      prechart (sixNodePositiveTangentCurrentUpperNormal lam base) 0
        curveV curveU) := by
  dsimp only
  let prechart := d.positiveHorizontalPreChart
    hr₀r₁ hr₀a hr₁a hord.injective hbase hsum hfixed
  let prechart' :=
    (d.positiveHorizontalPreInverseLinearEquiv
      hr₀r₁ hr₀a hr₁a hord.injective hbase hsum hfixed).symm
  let preinverse := d.positiveHorizontalPreInverse
    hord.injective hbase hsum hfixed
  let curveV := d.positiveSameFreeKCurve hord.injective hsum
  let curveU := d.positiveMixedFreeKCurve hord.injective hsum
  have hrs : rho < sigma :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  have hpre : ContDiffAt ℝ 8 prechart 0 := by
    simpa only [prechart] using d.positiveHorizontalPreChart_contDiffAt_eight
      hr₀r₁ hr₀a hr₁a hord.injective hbase hsum hfixed
  have hpre' : HasFDerivAt prechart
      (prechart' : SixNodeProbabilityTangent →L[ℝ]
        HorizontalNormalCrossingCoord ℝ) 0 := by
    simpa only [prechart, prechart'] using
      d.hasFDerivAt_positiveHorizontalPreChart
        hr₀r₁ hr₀a hr₁a hord.injective hbase hsum hfixed
  have hpre₀ : prechart 0 = 0 := by
    simpa only [prechart] using d.positiveHorizontalPreChart_zero
      hr₀r₁ hr₀a hr₁a hord.injective hbase hsum hfixed
  obtain ⟨hlowerSmooth, hupperSmooth⟩ :=
    contDiffAt_sixNodePositiveTangentCurrentNormals
      hord.injective hbase hfixed hK hrs
  obtain ⟨hlower₀, hupper₀⟩ :=
    sixNodePositiveTangentCurrentNormals_zero_of_positive_fixedSheet
      hord.injective hbase hfixed
  obtain ⟨hlowerDeriv, hupperDeriv⟩ :=
    fderiv_sixNodePositiveTangentCurrentNormals_ne_of_quadraticGcd
      hord hbase hsum hfixed hK hrho hsigma hG hA hB hPA hQB hcoprime
  have hcurveVT : Tendsto curveV (nhds 0) (nhds 0) := by
    simpa only [curveV] using d.tendsto_positiveSameFreeKCurve
      hord.injective hbase hsum hfixed hQzero
  have hcurveUT : Tendsto curveU (nhds 0) (nhds 0) := by
    simpa only [curveU] using d.tendsto_positiveMixedFreeKCurve
      hord.injective hbase hsum hfixed hQzero
  let axisV : SixNodePositiveQuadraticGcdAxisParameter →
      HorizontalNormalCrossingCoord ℝ :=
    fun p ↦ ((p, (0 : ℝ)), (0 : ℝ))
  let axisU : SixNodePositiveQuadraticGcdAxisParameter →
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
  have hpreinverseChart := d.eventually_positiveHorizontalPreChart_preInverse
    hr₀r₁ hr₀a hr₁a hord.injective hbase hsum hfixed
  have hpreV := haxisV.eventually hpreinverseChart
  have hpreU := haxisU.eventually hpreinverseChart
  have heqV := d.eventually_positiveHorizontalPreInverse_sameAxis_eq_curve
    hord.injective hbase hsum hfixed hPzero hQzero
  have heqU := d.eventually_positiveHorizontalPreInverse_mixedAxis_eq_curve
    hord.injective hbase hsum hfixed hPzero hQzero
  have hnormalV :=
    d.eventually_positiveHorizontalPreInverse_sameAxis_normals_zero
      hord.injective hbase hsum hfixed hPzero hQzero
  have hnormalU :=
    d.eventually_positiveHorizontalPreInverse_mixedAxis_normals_zero
      hord.injective hbase hsum hfixed hPzero hQzero
  have hcurveVBoth :
      ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
        prechart (curveV p) = ((p, 0), 0) ∧
          sixNodePositiveTangentCurrentLowerNormal lam base (curveV p) = 0 ∧
          sixNodePositiveTangentCurrentUpperNormal lam base (curveV p) = 0 := by
    filter_upwards [hpreV, heqV, hnormalV] with p hp heq hn
    have hp' : prechart (preinverse ((p, 0), 0)) = ((p, 0), 0) := by
      simpa only [axisV, prechart, preinverse] using hp
    have heq' : preinverse ((p, 0), 0) = curveV p := by
      simpa only [preinverse, curveV] using heq
    have hn' :
        sixNodePositiveTangentCurrentLowerNormal lam base
            (preinverse ((p, 0), 0)) = 0 ∧
          sixNodePositiveTangentCurrentUpperNormal lam base
            (preinverse ((p, 0), 0)) = 0 := by
      simpa only [preinverse] using hn
    rw [heq'] at hp' hn'
    exact ⟨hp', hn'⟩
  have hcurveUBoth :
      ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
        prechart (curveU p) = (((p.1, 0), p.2), 0) ∧
          sixNodePositiveTangentCurrentLowerNormal lam base (curveU p) = 0 ∧
          sixNodePositiveTangentCurrentUpperNormal lam base (curveU p) = 0 := by
    filter_upwards [hpreU, heqU, hnormalU] with p hp heq hn
    have hp' : prechart (preinverse (((p.1, 0), p.2), 0)) =
        (((p.1, 0), p.2), 0) := by
      simpa only [axisU, prechart, preinverse] using hp
    have heq' : preinverse (((p.1, 0), p.2), 0) = curveU p := by
      simpa only [preinverse, curveU] using heq
    have hn' :
        sixNodePositiveTangentCurrentLowerNormal lam base
            (preinverse (((p.1, 0), p.2), 0)) = 0 ∧
          sixNodePositiveTangentCurrentUpperNormal lam base
            (preinverse (((p.1, 0), p.2), 0)) = 0 := by
      simpa only [preinverse] using hn
    rw [heq'] at hp' hn'
    exact ⟨hp', hn'⟩
  constructor
  · exact nonempty_primaryStraightenedCrossingAxesData
      hpre hpre' hpre₀ (hlowerSmooth.of_le (by norm_num)) hlower₀
        hlowerDeriv hcurveVT hcurveUT
        (by
          filter_upwards [hcurveVBoth] with p hp
          exact ⟨hp.1, hp.2.1⟩)
        (by
          filter_upwards [hcurveUBoth] with p hp
          exact ⟨hp.1, hp.2.1⟩)
  · exact nonempty_primaryStraightenedCrossingAxesData
      hpre hpre' hpre₀ (hupperSmooth.of_le (by norm_num)) hupper₀
        hupperDeriv hcurveVT hcurveUT
        (by
          filter_upwards [hcurveVBoth] with p hp
          exact ⟨hp.1, hp.2.2⟩)
        (by
          filter_upwards [hcurveUBoth] with p hp
          exact ⟨hp.1, hp.2.2⟩)

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
