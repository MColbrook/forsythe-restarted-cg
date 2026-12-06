module

public import ProofProject.SixNodeTwoFaceCubicGcdFourLineAnalyticChart

@[expose] public section


/-!
# Analytic local inverse of the signed two-face raw four-line chart

The signed cubic-root chart has an invertible first jet when its three base
roots are distinct. This module gives the corresponding analytic inverse
in the exact raw coordinate order, together with the local right-inverse
identity used to transport analytic germ decompositions.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- A total-function representative of the local inverse of the lower raw
four-line chart. -/
noncomputable def twoFaceLowerRawFourLineChartInverse
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta →
      SixNodeCubicGcdFourLineSource :=
  (d.twoFaceLowerRawFourLineChart_contDiffAt_top
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed).localInverse
      (d.hasFDerivAt_twoFaceLowerRawFourLineChart_equiv
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hfixed) (by simp)

@[simp]
theorem twoFaceLowerRawFourLineChartInverse_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed 0 = 0 := by
  let chart := d.twoFaceLowerRawFourLineChart
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let hC : ContDiffAt ℝ ⊤ chart 0 :=
    d.twoFaceLowerRawFourLineChart_contDiffAt_top
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let hD := d.hasFDerivAt_twoFaceLowerRawFourLineChart_equiv
    hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
      hsum hdet henergy hfixed
  have himage := hC.localInverse_apply_image hD (by simp)
  have hchart0 : chart 0 = 0 := by
    exact d.twoFaceLowerRawFourLineChart_zero
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  simpa only [twoFaceLowerRawFourLineChartInverse, chart, hC, hD,
    hchart0] using himage

/-- The selected local inverse is analytic at the raw collision point. -/
theorem twoFaceLowerRawFourLineChartInverse_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    AnalyticAt ℝ
      (d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  let chart := d.twoFaceLowerRawFourLineChart
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let hC : ContDiffAt ℝ ⊤ chart 0 :=
    d.twoFaceLowerRawFourLineChart_contDiffAt_top
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let hD : HasFDerivAt chart
      (d.twoFaceLowerRawFourLineChartLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hfixed :
        SixNodeCubicGcdFourLineSource →L[ℝ]
          SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) 0 :=
    d.hasFDerivAt_twoFaceLowerRawFourLineChart_equiv
      hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hfixed
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hC.toOpenPartialHomeomorph chart hD hn
  have hx : (0 : SixNodeCubicGcdFourLineSource) ∈ e.source :=
    hC.mem_toOpenPartialHomeomorph_source hD hn
  have hA : AnalyticAt ℝ chart 0 :=
    d.twoFaceLowerRawFourLineChart_analyticAt
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hderiv : fderiv ℝ chart 0 =
      (d.twoFaceLowerRawFourLineChartLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hfixed :
        SixNodeCubicGcdFourLineSource →L[ℝ]
          SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) := hD.fderiv
  have hinv := e.analyticAt_symm' hx hA hderiv
  have hchart0 : chart 0 = 0 := by
    exact d.twoFaceLowerRawFourLineChart_zero
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have he0 : e 0 = 0 := by
    change chart 0 = 0
    exact hchart0
  rw [he0] at hinv
  change AnalyticAt ℝ
    (d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0
  simpa only [twoFaceLowerRawFourLineChartInverse, e, hC, hD, chart,
    ContDiffAt.toOpenPartialHomeomorph, ContDiffAt.localInverse,
    HasStrictFDerivAt.localInverse_def] using hinv

/-- The raw chart followed by its selected local inverse is eventually the
identity. -/
theorem eventually_twoFaceLowerRawFourLineChart_rightInverse
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta in nhds 0,
      d.twoFaceLowerRawFourLineChart
          hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
          (d.twoFaceLowerRawFourLineChartInverse hr₀r₁ hr₀r₂ hr₁r₂
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed p) =
        p := by
  let chart := d.twoFaceLowerRawFourLineChart
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let hC : ContDiffAt ℝ ⊤ chart 0 :=
    d.twoFaceLowerRawFourLineChart_contDiffAt_top
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let hD := d.hasFDerivAt_twoFaceLowerRawFourLineChart_equiv
    hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
      hsum hdet henergy hfixed
  have hstrict := hC.hasStrictFDerivAt' hD (by simp)
  have hright := hstrict.eventually_right_inverse
  have hchart0 : chart 0 = 0 := by
    exact d.twoFaceLowerRawFourLineChart_zero
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  simpa only [twoFaceLowerRawFourLineChartInverse, chart, hC, hD,
    ContDiffAt.localInverse, hchart0] using hright

end SixNodeCubicGcdSplitRootData

end

end ProofProject
