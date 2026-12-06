module

public import ProofProject.SixNodeOneFaceCubicGcdFourLineAnalyticChart

@[expose] public section


/-!
# Analytic local inverse of the signed one-face four-line chart

The signed cubic-root chart has an invertible first jet when its three base
roots are distinct. This module gives its analytic local inverse and the
eventual right-inverse identity used to transport analytic current-normal
squares to the one-face weight chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 3000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- A total-function representative of the local inverse of the signed
one-face four-line chart. -/
noncomputable def oneFaceFourLineChartInverse
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    SixNodeOneFaceWeightChartSpace alpha →
      SixNodeCubicGcdFourLineSource := by
  let chart := d.oneFaceFourLineChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let hC : ContDiffAt ℝ ⊤ chart 0 :=
    (d.oneFaceFourLineChart_analyticAt
      hlam hap hbaseAlpha hsum hdet henergy hfixed).contDiffAt
  exact hC.localInverse
    (d.hasFDerivAt_oneFaceFourLineChart_equiv
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (by simp)

@[simp]
theorem oneFaceFourLineChartInverse_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    d.oneFaceFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
      hlam hap hbaseAlpha hsum hdet henergy hfixed 0 = 0 := by
  let chart := d.oneFaceFourLineChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let hC : ContDiffAt ℝ ⊤ chart 0 :=
    (d.oneFaceFourLineChart_analyticAt
      hlam hap hbaseAlpha hsum hdet henergy hfixed).contDiffAt
  let hD := d.hasFDerivAt_oneFaceFourLineChart_equiv
    hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
  have himage := hC.localInverse_apply_image hD (by simp)
  have hchart0 : chart 0 = 0 := by
    calc
      chart 0 = sixNodeOneFaceWeightChartOrigin alpha := by
        simpa only [chart] using d.oneFaceFourLineChart_zero
          hlam hap hbaseAlpha hsum hdet henergy hfixed
      _ = 0 := by
        apply Prod.ext <;> rfl
  simpa only [oneFaceFourLineChartInverse, chart, hC, hD, hchart0] using
    himage

/-- The selected one-face local inverse is analytic at the collision. -/
theorem oneFaceFourLineChartInverse_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    AnalyticAt ℝ
      (d.oneFaceFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  let chart := d.oneFaceFourLineChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let hC : ContDiffAt ℝ ⊤ chart 0 :=
    (d.oneFaceFourLineChart_analyticAt
      hlam hap hbaseAlpha hsum hdet henergy hfixed).contDiffAt
  let hD : HasFDerivAt chart
      (d.oneFaceFourLineChartLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed :
        SixNodeCubicGcdFourLineSource →L[ℝ]
          SixNodeOneFaceWeightChartSpace alpha) 0 :=
    d.hasFDerivAt_oneFaceFourLineChart_equiv
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hC.toOpenPartialHomeomorph chart hD hn
  have hx : (0 : SixNodeCubicGcdFourLineSource) ∈ e.source :=
    hC.mem_toOpenPartialHomeomorph_source hD hn
  have hA : AnalyticAt ℝ chart 0 :=
    d.oneFaceFourLineChart_analyticAt
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hderiv : fderiv ℝ chart 0 =
      (d.oneFaceFourLineChartLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed :
        SixNodeCubicGcdFourLineSource →L[ℝ]
          SixNodeOneFaceWeightChartSpace alpha) := hD.fderiv
  have hinv := e.analyticAt_symm' hx hA hderiv
  have hchart0 : chart 0 = 0 := by
    calc
      chart 0 = sixNodeOneFaceWeightChartOrigin alpha := by
        simpa only [chart] using d.oneFaceFourLineChart_zero
          hlam hap hbaseAlpha hsum hdet henergy hfixed
      _ = 0 := by
        apply Prod.ext <;> rfl
  have he0 : e 0 = 0 := by
    change chart 0 = 0
    exact hchart0
  rw [he0] at hinv
  change AnalyticAt ℝ
    (d.oneFaceFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
      hlam hap hbaseAlpha hsum hdet henergy hfixed) 0
  simpa only [oneFaceFourLineChartInverse, e, hC, hD, chart,
    ContDiffAt.toOpenPartialHomeomorph, ContDiffAt.localInverse,
    HasStrictFDerivAt.localInverse_def] using hinv

/-- The one-face chart followed by its selected local inverse is eventually
the identity. -/
theorem eventually_oneFaceFourLineChart_rightInverse
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p : SixNodeOneFaceWeightChartSpace alpha in nhds 0,
      d.oneFaceFourLineChart
          hlam hap hbaseAlpha hsum hdet henergy hfixed
          (d.oneFaceFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
            hlam hap hbaseAlpha hsum hdet henergy hfixed p) = p := by
  let chart := d.oneFaceFourLineChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let hC : ContDiffAt ℝ ⊤ chart 0 :=
    (d.oneFaceFourLineChart_analyticAt
      hlam hap hbaseAlpha hsum hdet henergy hfixed).contDiffAt
  let hD := d.hasFDerivAt_oneFaceFourLineChart_equiv
    hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hstrict := hC.hasStrictFDerivAt' hD (by simp)
  have hright := hstrict.eventually_right_inverse
  have hchart0 : chart 0 = 0 := by
    calc
      chart 0 = sixNodeOneFaceWeightChartOrigin alpha := by
        simpa only [chart] using d.oneFaceFourLineChart_zero
          hlam hap hbaseAlpha hsum hdet henergy hfixed
      _ = 0 := by
        apply Prod.ext <;> rfl
  simpa only [oneFaceFourLineChartInverse, chart, hC, hD,
    ContDiffAt.localInverse, hchart0] using hright

/-- The selected local inverse followed by the one-face chart is eventually
the identity on four-line source coordinates. -/
theorem eventually_oneFaceFourLineChart_leftInverse
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ∀ᶠ x : SixNodeCubicGcdFourLineSource in nhds 0,
      d.oneFaceFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
          hlam hap hbaseAlpha hsum hdet henergy hfixed
          (d.oneFaceFourLineChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed x) = x := by
  let chart := d.oneFaceFourLineChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  let hC : ContDiffAt ℝ ⊤ chart 0 :=
    (d.oneFaceFourLineChart_analyticAt
      hlam hap hbaseAlpha hsum hdet henergy hfixed).contDiffAt
  let hD := d.hasFDerivAt_oneFaceFourLineChart_equiv
    hr₀r₁ hr₀r₂ hr₁r₂ hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hstrict := hC.hasStrictFDerivAt' hD (by simp)
  simpa only [oneFaceFourLineChartInverse, chart, hC, hD,
    ContDiffAt.localInverse] using hstrict.eventually_left_inverse

end SixNodeCubicGcdSplitRootData

end

end ProofProject
