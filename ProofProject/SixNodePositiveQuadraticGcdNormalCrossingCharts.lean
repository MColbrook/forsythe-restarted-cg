module

public import ProofProject.SixNodePositiveQuadraticGcdDiagonalCrossing

@[expose] public section


/-!
# Positive quadratic-gcd normal-crossing charts

This module combines the primary-straightened same/mixed allocation axes
with the exact divided-difference diagonal crossing.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 6000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Generic final constructor specialized to a primary-straightened chart. -/
theorem exists_horizontalNormalCrossingChartData_of_positivePrimaryData_with_chart
    {prechart : E → HorizontalNormalCrossingCoord ℝ}
    {primary opposite : E → ℝ} {x₀ : E}
    {curveV curveU : SixNodePositiveQuadraticGcdAxisParameter → E}
    (data : PrimaryStraightenedCrossingAxesData
      prechart primary x₀ curveV curveU)
    (hopposite : ContDiffAt ℝ 8 opposite x₀)
    (hvalueV : ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      opposite (data.inverse ((p, 0), 0)) = 0)
    (hvalueU : ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      opposite (data.inverse (((p.1, 0), p.2), 0)) = 0)
    {scale : ℝ → ℝ}
    (hscale : ContDiffAt ℝ 2 scale 0) (hscale₀ : scale 0 ≠ 0)
    (hdiagonal : ∀ᶠ t in nhds (0 : ℝ),
      scale t * opposite
        (data.inverse (((((0 : ℝ), 0), t), t), 0)) = 4 * t ^ 2) :
    ∃ chartData : HorizontalNormalCrossingChartData (P := ℝ)
      primary opposite (fun x ↦ (prechart x).1.1.1.2) x₀,
      chartData.chart = primaryStraightenedChart prechart primary := by
  have hhorizontal : ∀ᶠ x in nhds x₀,
      (prechart x).1.1.1.2 =
        (primaryStraightenedChart prechart primary x).1.1.1.2 :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  have hprimary : ∀ᶠ x in nhds x₀,
      primary x = (primaryStraightenedChart prechart primary x).2 :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  have hinsert : ContDiff ℝ 8
      (fun q : HorizontalNormalCrossingCore ℝ ↦ (q, (0 : ℝ))) := by
    fun_prop
  have hinverseInsert : ContDiffAt ℝ 8
      (fun q : HorizontalNormalCrossingCore ℝ ↦ data.inverse (q, 0)) 0 := by
    have hout : ContDiffAt ℝ 8 data.inverse
        ((fun q : HorizontalNormalCrossingCore ℝ ↦ (q, (0 : ℝ))) 0) := by
      convert data.inverse_contDiffAt using 1 <;> simp
    exact ContDiffAt.comp
      (f := fun q : HorizontalNormalCrossingCore ℝ ↦ (q, (0 : ℝ)))
        0 hout hinsert.contDiffAt
  have hg : ContDiffAt ℝ 8
      (fun q : HorizontalNormalCrossingCore ℝ ↦
        opposite (data.inverse (q, 0))) 0 := by
    have hout : ContDiffAt ℝ 8 opposite
        ((fun q : HorizontalNormalCrossingCore ℝ ↦ data.inverse (q, 0)) 0) := by
      change ContDiffAt ℝ 8 opposite
        (data.inverse (0 : HorizontalNormalCrossingCoord ℝ))
      rw [data.inverse_base]
      exact hopposite
    exact ContDiffAt.comp
      (f := fun q : HorizontalNormalCrossingCore ℝ ↦ data.inverse (q, 0))
        0 hout hinverseInsert
  have hlinear : fderiv ℝ
      (fun q : HorizontalNormalCrossingCore ℝ ↦
        opposite (data.inverse (q, 0))) 0 = 0 :=
    fderiv_horizontalNormalCrossingCore_eq_zero_of_axes
      (hg.differentiableAt (by norm_num)) hvalueV hvalueU
  obtain ⟨chartData, hchart⟩ :=
    exists_horizontalNormalCrossingChartData_of_straightenedAxes_scaledDiagonal
      data.chart_contDiffAt data.chart_hasFDerivAt data.chart_base
      data.inverse_contDiffAt data.inverse_base data.inverse_chart hopposite
      hhorizontal hprimary hvalueV hvalueU hlinear hscale hscale₀
      (by norm_num : (4 : ℝ) ≠ 0) hdiagonal
  exact ⟨chartData, hchart⟩

/-- Compatibility wrapper retaining the geometric package alone. -/
theorem nonempty_horizontalNormalCrossingChartData_of_positivePrimaryData
    {prechart : E → HorizontalNormalCrossingCoord ℝ}
    {primary opposite : E → ℝ} {x₀ : E}
    {curveV curveU : SixNodePositiveQuadraticGcdAxisParameter → E}
    (data : PrimaryStraightenedCrossingAxesData
      prechart primary x₀ curveV curveU)
    (hopposite : ContDiffAt ℝ 8 opposite x₀)
    (hvalueV : ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      opposite (data.inverse ((p, 0), 0)) = 0)
    (hvalueU : ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      opposite (data.inverse (((p.1, 0), p.2), 0)) = 0)
    {scale : ℝ → ℝ}
    (hscale : ContDiffAt ℝ 2 scale 0) (hscale₀ : scale 0 ≠ 0)
    (hdiagonal : ∀ᶠ t in nhds (0 : ℝ),
      scale t * opposite
        (data.inverse (((((0 : ℝ), 0), t), t), 0)) = 4 * t ^ 2) :
    Nonempty (HorizontalNormalCrossingChartData (P := ℝ)
      primary opposite (fun x ↦ (prechart x).1.1.1.2) x₀) := by
  obtain ⟨d, _⟩ :=
    exists_horizontalNormalCrossingChartData_of_positivePrimaryData_with_chart
      data hopposite hvalueV hvalueU hscale hscale₀ hdiagonal
  exact ⟨d⟩

namespace SixNodeQuadraticGcdSplitRootData

variable {r₀ r₁ a b : ℝ}

/-- Explicit split-root data yield both positive normal-crossing charts. -/
theorem nonempty_positiveQuadraticGcd_horizontalNormalCrossingCharts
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
    ∃ lowerHorizontal upperHorizontal : SixNodeProbabilityTangent → ℝ,
      Nonempty (HorizontalNormalCrossingChartData (P := ℝ)
        (sixNodePositiveTangentCurrentLowerNormal lam base)
        (sixNodePositiveTangentCurrentUpperNormal lam base)
        lowerHorizontal 0) ∧
      Nonempty (HorizontalNormalCrossingChartData (P := ℝ)
        (sixNodePositiveTangentCurrentUpperNormal lam base)
        (sixNodePositiveTangentCurrentLowerNormal lam base)
        upperHorizontal 0) := by
  dsimp only
  let prechart := d.positiveHorizontalPreChart
    hr₀r₁ hr₀a hr₁a hord.injective hbase hsum hfixed
  let curveV := d.positiveSameFreeKCurve hord.injective hsum
  let curveU := d.positiveMixedFreeKCurve hord.injective hsum
  have hrs : rho < sigma :=
    hrho.2.trans (hord.2.2.1.trans hsigma.1)
  obtain ⟨⟨lowerData⟩, ⟨upperData⟩⟩ :=
    d.nonempty_positiveQuadraticGcdPrimaryStraightenedCrossingAxesData
      hr₀r₁ hr₀a hr₁a hord hbase hsum hfixed hPzero hQzero hK
        hrho hsigma hG hA hB hPA hQB hcoprime
  have heqV := d.eventually_positiveHorizontalPreInverse_sameAxis_eq_curve
    hord.injective hbase hsum hfixed hPzero hQzero
  have heqU := d.eventually_positiveHorizontalPreInverse_mixedAxis_eq_curve
    hord.injective hbase hsum hfixed hPzero hQzero
  have hnV := d.eventually_positiveHorizontalPreInverse_sameAxis_normals_zero
    hord.injective hbase hsum hfixed hPzero hQzero
  have hnU := d.eventually_positiveHorizontalPreInverse_mixedAxis_normals_zero
    hord.injective hbase hsum hfixed hPzero hQzero
  have hvalueLowerV : ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      sixNodePositiveTangentCurrentUpperNormal lam base
        (lowerData.inverse ((p, 0), 0)) = 0 := by
    filter_upwards [lowerData.inverse_v_axis, heqV, hnV] with p hi he hn
    rw [hi, ← he]
    exact hn.2
  have hvalueLowerU : ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      sixNodePositiveTangentCurrentUpperNormal lam base
        (lowerData.inverse (((p.1, 0), p.2), 0)) = 0 := by
    filter_upwards [lowerData.inverse_u_axis, heqU, hnU] with p hi he hn
    rw [hi, ← he]
    exact hn.2
  have hvalueUpperV : ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      sixNodePositiveTangentCurrentLowerNormal lam base
        (upperData.inverse ((p, 0), 0)) = 0 := by
    filter_upwards [upperData.inverse_v_axis, heqV, hnV] with p hi he hn
    rw [hi, ← he]
    exact hn.1
  have hvalueUpperU : ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      sixNodePositiveTangentCurrentLowerNormal lam base
        (upperData.inverse (((p.1, 0), p.2), 0)) = 0 := by
    filter_upwards [upperData.inverse_u_axis, heqU, hnU] with p hi he hn
    rw [hi, ← he]
    exact hn.1
  obtain ⟨hlowerSmooth, hupperSmooth⟩ :=
    contDiffAt_sixNodePositiveTangentCurrentNormals
      hord.injective hbase hfixed hK hrs
  have hlowerDiagonal := d.eventually_positiveLower_diagonal_scaled_crossing
    hr₀r₁ hr₀a hr₁a hord.injective hbase hsum hfixed hPzero hK hrs lowerData
  have hupperDiagonal := d.eventually_positiveUpper_diagonal_scaled_crossing
    hr₀r₁ hr₀a hr₁a hord.injective hbase hsum hfixed hPzero hK hrs upperData
  have hlowerChart :=
    nonempty_horizontalNormalCrossingChartData_of_positivePrimaryData
      lowerData (hupperSmooth.of_le (by norm_num)) hvalueLowerV hvalueLowerU
      (d.positiveLowerNormalCrossingScale_contDiffAt
        (sixNodeNodalPolynomial lam) rho sigma)
      (d.positiveLowerNormalCrossingScale_ne_zero
        hr₀r₁ hbase hord hrs.ne hsigma)
      hlowerDiagonal
  have hupperChart :=
    nonempty_horizontalNormalCrossingChartData_of_positivePrimaryData
      upperData (hlowerSmooth.of_le (by norm_num)) hvalueUpperV hvalueUpperU
      (d.positiveUpperNormalCrossingScale_contDiffAt
        (sixNodeNodalPolynomial lam) rho sigma)
      (d.positiveUpperNormalCrossingScale_ne_zero
        hr₀r₁ hbase hord hrs.ne hrho)
      hupperDiagonal
  exact ⟨(fun x ↦ (prechart x).1.1.1.2),
    (fun x ↦ (prechart x).1.1.1.2), hlowerChart, hupperChart⟩

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
