module

public import ProofProject.SixNodeTwoFaceCubicGcdFourLineChart
public import ProofProject.SixNodeSignedSourceActualColonAdapter

@[expose] public section


/-!
# The signed two-face four-line chart in raw order

The endpoint-weight chart stores the signed amplitudes as a pair. The raw
lower chart stores the same coordinates as a nested product, with the
primary amplitude next to the retained tangent and the opposite amplitude
last. This module gives the exact continuous-linear association and
transports the four-line chart, including its invertible first jet.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 4000000

/-- Reassociate the signed endpoint weight chart into lower raw collision order. -/
noncomputable def sixNodeTwoFaceWeightToLowerRawLinearEquiv
    (gamma beta : Fin 6) :
    SixNodeSignedEndpointWeightChartSpace gamma beta ≃L[ℝ]
      ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :=
  (LinearIsometryEquiv.prodAssoc ℝ
    (sixNodeSignedEndpointRetainedTangent gamma beta) ℝ ℝ).symm
      |>.toContinuousLinearEquiv

@[simp]
theorem sixNodeTwoFaceWeightToLowerRawLinearEquiv_apply
    (gamma beta : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) :
    sixNodeTwoFaceWeightToLowerRawLinearEquiv gamma beta p =
      ((p.1, p.2.1), p.2.2) :=
  rfl

@[simp]
theorem sixNodeTwoFaceWeightToLowerRawLinearEquiv_zero
    (gamma beta : Fin 6) :
    sixNodeTwoFaceWeightToLowerRawLinearEquiv gamma beta
        (sixNodeSignedEndpointWeightChartOrigin gamma beta) = 0 := by
  rfl

/-- The four-line chart, now valued in the exact lower raw source used by the coefficient germs. -/
def SixNodeCubicGcdSplitRootData.twoFaceLowerRawFourLineChart
    {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
  sixNodeTwoFaceWeightToLowerRawLinearEquiv gamma beta
    (d.twoFaceFourLineChart
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed x)

@[simp]
theorem SixNodeCubicGcdSplitRootData.twoFaceLowerRawFourLineChart_zero
    {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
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
    d.twoFaceLowerRawFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed 0 =
      0 := by
  simp [SixNodeCubicGcdSplitRootData.twoFaceLowerRawFourLineChart,
    sixNodeSignedEndpointWeightChartOrigin]

theorem SixNodeCubicGcdSplitRootData.twoFaceLowerRawFourLineChart_contDiffAt_twelve
    {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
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
    ContDiffAt ℝ 12
      (d.twoFaceLowerRawFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  exact
    (sixNodeTwoFaceWeightToLowerRawLinearEquiv gamma beta).contDiff.contDiffAt.comp
      0 (d.twoFaceFourLineChart_contDiffAt_twelve
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)

theorem SixNodeCubicGcdSplitRootData.twoFaceLowerRawFourLineChart_contDiffAt_top
    {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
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
    ContDiffAt ℝ ⊤
      (d.twoFaceLowerRawFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  exact
    (sixNodeTwoFaceWeightToLowerRawLinearEquiv gamma beta).contDiff.contDiffAt.comp
      0 (d.twoFaceFourLineChart_contDiffAt_top
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)

/-- The exact invertible first jet in lower raw collision order. -/
noncomputable def SixNodeCubicGcdSplitRootData.twoFaceLowerRawFourLineChartLinearEquiv
    {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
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
    SixNodeCubicGcdFourLineSource ≃L[ℝ]
      ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :=
  (d.twoFaceFourLineChartLinearEquiv
    hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
      hsum hdet henergy hfixed).trans
    (sixNodeTwoFaceWeightToLowerRawLinearEquiv gamma beta)

theorem SixNodeCubicGcdSplitRootData.hasFDerivAt_twoFaceLowerRawFourLineChart_equiv
    {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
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
    HasFDerivAt
      (d.twoFaceLowerRawFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (d.twoFaceLowerRawFourLineChartLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hfixed :
        SixNodeCubicGcdFourLineSource →L[ℝ]
          ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ)) 0 := by
  exact
    (sixNodeTwoFaceWeightToLowerRawLinearEquiv gamma beta).hasFDerivAt.comp
      0 (d.hasFDerivAt_twoFaceFourLineChart_equiv
        hr₀r₁ hr₀r₂ hr₁r₂ hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hfixed)

end

end ProofProject
