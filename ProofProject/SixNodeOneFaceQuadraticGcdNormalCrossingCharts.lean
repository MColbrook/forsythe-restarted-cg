module

public import ProofProject.SixNodeOneFaceQuadraticGcdDiagonalCrossing
public import ProofProject.SixNodePositiveQuadraticGcdNormalCrossingCharts

@[expose] public section


/-!
# One-face quadratic-gcd normal-crossing charts

This module combines the signed one-face primary-straightened axes with the
exact diagonal crossing. The preliminary chart's horizontal coordinate is
identified locally with the signed missing amplitude, so the final
chart data use `fun p => p.2`, as required by the boundary square-division
interface.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

set_option maxHeartbeats 8000000

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- The reordered crossed-root inverse reads its signed-amplitude coordinate
literally. -/
theorem eventually_oneFaceHorizontalPreInverse_signedAmplitude
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ∀ᶠ q : HorizontalNormalCrossingCoord ℝ in nhds 0,
      (d.oneFaceHorizontalPreInverse
          hlam hap hbaseAlpha hsum hdet henergy hfixed q).2 =
        q.1.1.1.2 := by
  have ht : Tendsto
      (fun q : HorizontalNormalCrossingCoord ℝ ↦
        sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm q)
      (nhds 0) (nhds 0) := by
    have h : Tendsto
      (fun q : HorizontalNormalCrossingCoord ℝ ↦
        sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm q)
      (nhds 0)
      (nhds (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm 0)) :=
        sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm.continuous
          |>.continuousAt
    rw [map_zero] at h
    exact h
  have hread := ht.eventually
    (d.eventually_oneFacePKSignedCoordinateMap_oneFaceCrossedKChart
      hlam hap hbaseAlpha hsum hdet henergy hfixed)
  filter_upwards [hread] with q hq
  have hx := congrArg Prod.snd hq
  simpa only [oneFaceHorizontalPreInverse,
    sixNodeOneFacePKSignedCoordinateMap, oneFaceCrossedKStateMap,
    sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv_symm_apply] using hx

/-- Near the one-face base, the preliminary chart's horizontal coordinate is
the signed missing amplitude. -/
theorem eventually_oneFaceHorizontalPreChart_signedAmplitude
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ∀ᶠ x : SixNodeOneFaceWeightChartSpace alpha in
      nhds (sixNodeOneFaceWeightChartOrigin alpha),
      x.2 =
        (d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
          hlam hap hbaseAlpha hsum hdet henergy hfixed x).1.1.1.2 := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let prechart := d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let preinverse := d.oneFaceHorizontalPreInverse
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hpreT : Tendsto prechart (nhds origin) (nhds 0) := by
    have h := (d.oneFaceHorizontalPreChart_contDiffAt_eight
      hr₀r₁ hr₀a hr₁a hlam hap hbaseAlpha hsum hdet henergy hfixed)
        |>.continuousAt.tendsto
    change Tendsto prechart (nhds origin) (nhds (prechart origin)) at h
    rw [show prechart origin = 0 by
      simpa only [prechart, origin] using d.oneFaceHorizontalPreChart_origin
        hr₀r₁ hr₀a hr₁a hlam hap hbaseAlpha hsum hdet henergy hfixed] at h
    exact h
  have hamp := hpreT.eventually
    (d.eventually_oneFaceHorizontalPreInverse_signedAmplitude
      hlam hap hbaseAlpha hsum hdet henergy hfixed)
  have hinverse := d.eventually_oneFaceHorizontalPreInverse_preChart
    hr₀r₁ hr₀a hr₁a hlam hap hbaseAlpha hsum hdet henergy hfixed
  filter_upwards [hamp, hinverse] with x hx hinv
  have hinvSnd : (preinverse (prechart x)).2 = x.2 := by
    simpa only [preinverse, prechart] using congrArg Prod.snd hinv
  have hx' : (preinverse (prechart x)).2 = (prechart x).1.1.1.2 := by
    simpa only [preinverse, prechart] using hx
  exact hinvSnd.symm.trans hx'

/-- Explicit split-root data at a regular one-face quadratic-gcd point yield
both normal-crossing charts, with the horizontal function fixed to the
signed amplitude. -/
theorem exists_oneFaceQuadraticGcd_horizontalNormalCrossingCharts_with_charts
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
    (∃ chart : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) origin,
      chart.chart = primaryStraightenedChart prechart
        (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)) ∧
    (∃ chart : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) origin,
      chart.chart = primaryStraightenedChart prechart
        (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)) := by
  dsimp only
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let prechart := d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
    hord.injective hap hbaseAlpha hsum hdet henergy hfixed
  let curveV := d.oneFaceSameFreeKCurve
    hord.injective hbaseAlpha hap hsum
  let curveU := d.oneFaceMixedFreeKCurve
    hord.injective hbaseAlpha hap hsum
  have hrs : rho < sigma :=
    hrho.2.trans_lt (hord.2.2.1.trans_le hsigma.1)
  obtain ⟨⟨lowerData⟩, ⟨upperData⟩⟩ :=
    d.nonempty_oneFaceQuadraticGcdPrimaryStraightenedCrossingAxesData
      hr₀r₁ hr₀a hr₁a hord hbaseNonneg hbaseAlpha hap hsum hdet henergy
        hdetNext henergyNext hfixed hPzero hQzero hK hrho hsigma
        hG hA hB hPA hQB hcoprime
  have heqV := d.eventually_oneFaceHorizontalPreInverse_sameAxis_eq_curve
    hord.injective hbaseAlpha hap hsum hdet henergy hdetNext hfixed
      hPzero hQzero
  have heqU := d.eventually_oneFaceHorizontalPreInverse_mixedAxis_eq_curve
    hord.injective hbaseAlpha hap hsum hdet henergy hdetNext hfixed
      hPzero hQzero
  have hnV := d.eventually_oneFaceHorizontalPreInverse_sameAxis_normals_zero
    hord.injective hbaseAlpha hap hsum hdet henergy hdetNext hfixed
      hPzero hQzero
  have hnU := d.eventually_oneFaceHorizontalPreInverse_mixedAxis_normals_zero
    hord.injective hbaseAlpha hap hsum hdet henergy hdetNext hfixed
      hPzero hQzero
  have hvalueLowerV :
      ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
          (lowerData.inverse ((p, 0), 0)) = 0 := by
    filter_upwards [lowerData.inverse_v_axis, heqV, hnV] with p hi he hn
    rw [hi, ← he]
    exact hn.2
  have hvalueLowerU :
      ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
          (lowerData.inverse (((p.1, 0), p.2), 0)) = 0 := by
    filter_upwards [lowerData.inverse_u_axis, heqU, hnU] with p hi he hn
    rw [hi, ← he]
    exact hn.2
  have hvalueUpperV :
      ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
          (upperData.inverse ((p, 0), 0)) = 0 := by
    filter_upwards [upperData.inverse_v_axis, heqV, hnV] with p hi he hn
    rw [hi, ← he]
    exact hn.1
  have hvalueUpperU :
      ∀ᶠ p : SixNodeOneFaceQuadraticGcdAxisParameter in nhds 0,
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
          (upperData.inverse (((p.1, 0), p.2), 0)) = 0 := by
    filter_upwards [upperData.inverse_u_axis, heqU, hnU] with p hi he hn
    rw [hi, ← he]
    exact hn.1
  obtain ⟨hlowerSmooth, hupperSmooth⟩ :=
    analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
        hdetNext henergyNext hK hrs
  have hlowerEight : ContDiffAt ℝ 8
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) :=
    hlowerSmooth.contDiffAt.of_le
      (show (8 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hupperEight : ContDiffAt ℝ 8
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) :=
    hupperSmooth.contDiffAt.of_le
      (show (8 : WithTop ℕ∞) ≤ ⊤ by simp)
  have henergyNonneg : 0 ≤ threeStepWeightEnergy lam base := by
    unfold threeStepWeightEnergy cubicMonicEnergy
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hbaseNonneg i) (sq_nonneg _)
  have henergyPos : 0 < threeStepWeightEnergy lam base :=
    lt_of_le_of_ne henergyNonneg henergy.symm
  have hlowerDiagonal := d.eventually_oneFaceLower_diagonal_scaled_crossing
    hr₀r₁ hr₀a hr₁a hord.injective hbaseAlpha hap hsum hdet henergy
      hdetNext henergyNext hfixed hPzero hK hrs lowerData
  have hupperDiagonal := d.eventually_oneFaceUpper_diagonal_scaled_crossing
    hr₀r₁ hr₀a hr₁a hord.injective hbaseAlpha hap hsum hdet henergy
      hdetNext henergyNext hfixed hPzero hK hrs upperData
  obtain ⟨lowerChart, hlowerChart⟩ :=
    exists_horizontalNormalCrossingChartData_of_positivePrimaryData_with_chart
      lowerData hupperEight
        hvalueLowerV hvalueLowerU
        (d.positiveLowerNormalCrossingScale_contDiffAt
          (sixNodeNodalPolynomial lam) rho sigma)
        (d.oneFaceLowerNormalCrossingScale_ne_zero
          hr₀r₁ henergyPos hord hrs.ne hsigma)
        hlowerDiagonal
  obtain ⟨upperChart, hupperChart⟩ :=
    exists_horizontalNormalCrossingChartData_of_positivePrimaryData_with_chart
      upperData hlowerEight
        hvalueUpperV hvalueUpperU
        (d.positiveUpperNormalCrossingScale_contDiffAt
          (sixNodeNodalPolynomial lam) rho sigma)
        (d.oneFaceUpperNormalCrossingScale_ne_zero
          hr₀r₁ henergyPos hord hrs.ne hrho)
        hupperDiagonal
  have hhorizontal := d.eventually_oneFaceHorizontalPreChart_signedAmplitude
    hr₀r₁ hr₀a hr₁a hord.injective hap hbaseAlpha hsum
      hdet henergy hfixed
  let lowerLiteral : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) origin := {
    chart := lowerChart.chart
    chart' := lowerChart.chart'
    unit := lowerChart.unit
    shear := lowerChart.shear
    chart_contDiffAt := lowerChart.chart_contDiffAt
    chart_hasFDerivAt := lowerChart.chart_hasFDerivAt
    chart_base := lowerChart.chart_base
    unit_contDiffAt := lowerChart.unit_contDiffAt
    shear_contDiffAt := lowerChart.shear_contDiffAt
    unit_ne := lowerChart.unit_ne
    horizontal_eq := by
      filter_upwards [hhorizontal, lowerChart.horizontal_eq] with x hx hc
      exact hx.trans hc
    primary_eq := lowerChart.primary_eq
    opposite_eq := lowerChart.opposite_eq
  }
  let upperLiteral : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) origin := {
    chart := upperChart.chart
    chart' := upperChart.chart'
    unit := upperChart.unit
    shear := upperChart.shear
    chart_contDiffAt := upperChart.chart_contDiffAt
    chart_hasFDerivAt := upperChart.chart_hasFDerivAt
    chart_base := upperChart.chart_base
    unit_contDiffAt := upperChart.unit_contDiffAt
    shear_contDiffAt := upperChart.shear_contDiffAt
    unit_ne := upperChart.unit_ne
    horizontal_eq := by
      filter_upwards [hhorizontal, upperChart.horizontal_eq] with x hx hc
      exact hx.trans hc
    primary_eq := upperChart.primary_eq
    opposite_eq := upperChart.opposite_eq
  }
  exact ⟨⟨lowerLiteral, hlowerChart⟩, ⟨upperLiteral, hupperChart⟩⟩

/-- The original chart package, with its two analytic chart formulae
available in the strengthened construction above. -/
theorem nonempty_oneFaceQuadraticGcd_horizontalNormalCrossingCharts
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
    Nonempty (HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) origin) ∧
    Nonempty (HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) origin) := by
  obtain ⟨⟨dl, _⟩, ⟨du, _⟩⟩ :=
    d.exists_oneFaceQuadraticGcd_horizontalNormalCrossingCharts_with_charts
      hr₀r₁ hr₀a hr₁a hord hbaseNonneg hbaseAlpha hap hsum hdet henergy
      hdetNext henergyNext hfixed hPzero hQzero hK hrho hsigma
      hG hA hB hPA hQB hcoprime
  exact ⟨⟨dl⟩, ⟨du⟩⟩

/-- Upper-deleted endpoint specialization.  The upper recovered root may be
either endpoint of the closed upper gap. -/
theorem
    nonempty_oneFaceQuadraticGcd_horizontalNormalCrossingCharts_of_upperDeleted
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ} {G A B : Polynomial ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 3 ∨ alpha = 4)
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
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma = lam alpha)
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    let origin := sixNodeOneFaceWeightChartOrigin alpha
    Nonempty (HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) origin) ∧
    Nonempty (HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) origin) := by
  have hrhoClosed : rho ∈ Icc (lam 1) (lam 2) :=
    ⟨hrho.1.le, hrho.2.le⟩
  have hsigmaClosed : sigma ∈ Icc (lam 3) (lam 4) := by
    rw [hsigma]
    rcases halpha with rfl | rfl
    · exact ⟨le_rfl, hord.2.2.2.1.le⟩
    · exact ⟨hord.2.2.2.1.le, le_rfl⟩
  exact d.nonempty_oneFaceQuadraticGcd_horizontalNormalCrossingCharts
    hr₀r₁ hr₀a hr₁a hord hbaseNonneg hbaseAlpha hap hsum hdet henergy
      hdetNext henergyNext hfixed hPzero hQzero hK hrhoClosed hsigmaClosed
      hG hA hB hPA hQB hcoprime

/-- Lower-deleted endpoint specialization. -/
theorem
    nonempty_oneFaceQuadraticGcd_horizontalNormalCrossingCharts_of_lowerDeleted
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ} {G A B : Polynomial ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hord : SixNodeStrictOrder lam)
    (halpha : alpha = 1 ∨ alpha = 2)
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
    (hrho : rho = lam alpha)
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    let origin := sixNodeOneFaceWeightChartOrigin alpha
    Nonempty (HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) origin) ∧
    Nonempty (HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) origin) := by
  have hrhoClosed : rho ∈ Icc (lam 1) (lam 2) := by
    rw [hrho]
    rcases halpha with rfl | rfl
    · exact ⟨le_rfl, hord.2.1.le⟩
    · exact ⟨hord.2.1.le, le_rfl⟩
  have hsigmaClosed : sigma ∈ Icc (lam 3) (lam 4) :=
    ⟨hsigma.1.le, hsigma.2.le⟩
  exact d.nonempty_oneFaceQuadraticGcd_horizontalNormalCrossingCharts
    hr₀r₁ hr₀a hr₁a hord hbaseNonneg hbaseAlpha hap hsum hdet henergy
      hdetNext henergyNext hfixed hPzero hQzero hK hrhoClosed hsigmaClosed
      hG hA hB hPA hQB hcoprime

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
