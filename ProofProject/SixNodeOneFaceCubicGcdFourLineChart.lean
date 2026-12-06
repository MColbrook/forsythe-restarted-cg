module

public import ProofProject.SixNodeOneFaceCubicGcdRootKChart
public import ProofProject.SixNodePositiveCubicGcdFourLineChart

@[expose] public section


/-!
# Signed four-line coordinates on a one-face cubic-gcd chart

The two passive coordinates are now the free linear coefficient of the
recovered quadratic and the signed missing amplitude. The remaining
three coordinates are the same four-line parameters used in the positive
chart. Thus the allocation generators retain the form
`((b-c-d) * b, c * d)` while the chart stays regular across the boundary.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 4000000

/-- Four-line coordinates expressed as signed one-face root/`K` coordinates.
The passive pair stores `(K₁,x)`, while
`q₀=c+d`, `q₁=c-d`, and `q₂=2b-c-d`. -/
def sixNodeOneFaceCubicGcdFourLineToRootK
    (x : SixNodeCubicGcdFourLineSource) :
    SixNodeOneFaceCubicGcdRootKSource :=
  ((![x.1.1.2 + x.1.2,
      x.1.1.2 - x.1.2,
      2 * x.2 - x.1.1.2 - x.1.2], x.1.1.1 0),
    x.1.1.1 1)

/-- The signed one-face four-line change of variables is a continuous linear
equivalence. -/
noncomputable def sixNodeOneFaceCubicGcdFourLineRootKLinearEquiv :
    SixNodeCubicGcdFourLineSource ≃L[ℝ]
      SixNodeOneFaceCubicGcdRootKSource :=
  ({
    toFun := sixNodeOneFaceCubicGcdFourLineToRootK
    invFun := fun p ↦
      (((![p.1.2, p.2], (p.1.1 0 + p.1.1 1) / 2),
          (p.1.1 0 - p.1.1 1) / 2),
        (p.1.1 2 + p.1.1 0) / 2)
    left_inv := by
      intro x
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · funext i
            fin_cases i <;>
              simp [sixNodeOneFaceCubicGcdFourLineToRootK]
          · simp [sixNodeOneFaceCubicGcdFourLineToRootK]
        · simp [sixNodeOneFaceCubicGcdFourLineToRootK]
      · simp [sixNodeOneFaceCubicGcdFourLineToRootK]
    right_inv := by
      intro p
      apply Prod.ext
      · apply Prod.ext
        · funext i
          fin_cases i <;>
            simp [sixNodeOneFaceCubicGcdFourLineToRootK] <;> ring
        · simp [sixNodeOneFaceCubicGcdFourLineToRootK]
      · simp [sixNodeOneFaceCubicGcdFourLineToRootK]
    map_add' := by
      intro x y
      apply Prod.ext
      · apply Prod.ext
        · funext i
          fin_cases i <;>
            simp [sixNodeOneFaceCubicGcdFourLineToRootK] <;> ring
        · simp [sixNodeOneFaceCubicGcdFourLineToRootK]
      · simp [sixNodeOneFaceCubicGcdFourLineToRootK]
    map_smul' := by
      intro c x
      apply Prod.ext
      · apply Prod.ext
        · funext i
          fin_cases i <;>
            simp [sixNodeOneFaceCubicGcdFourLineToRootK] <;> ring
        · simp [sixNodeOneFaceCubicGcdFourLineToRootK]
      · simp [sixNodeOneFaceCubicGcdFourLineToRootK]
  } : SixNodeCubicGcdFourLineSource ≃ₗ[ℝ]
      SixNodeOneFaceCubicGcdRootKSource).toContinuousLinearEquiv

@[simp]
theorem sixNodeOneFaceCubicGcdFourLineRootKLinearEquiv_apply
    (x : SixNodeCubicGcdFourLineSource) :
    sixNodeOneFaceCubicGcdFourLineRootKLinearEquiv x =
      sixNodeOneFaceCubicGcdFourLineToRootK x := rfl

theorem hasFDerivAt_sixNodeOneFaceCubicGcdFourLineToRootK :
    HasFDerivAt sixNodeOneFaceCubicGcdFourLineToRootK
      (sixNodeOneFaceCubicGcdFourLineRootKLinearEquiv :
        SixNodeCubicGcdFourLineSource →L[ℝ]
          SixNodeOneFaceCubicGcdRootKSource) 0 :=
  sixNodeOneFaceCubicGcdFourLineRootKLinearEquiv.hasFDerivAt

@[simp]
theorem sixNodeOneFaceCubicGcdFourLineToRootK_zero :
    sixNodeOneFaceCubicGcdFourLineToRootK 0 = 0 := by
  apply Prod.ext
  · apply Prod.ext
    · funext i
      fin_cases i <;> simp [sixNodeOneFaceCubicGcdFourLineToRootK]
    · simp [sixNodeOneFaceCubicGcdFourLineToRootK]
  · simp [sixNodeOneFaceCubicGcdFourLineToRootK]

theorem contDiff_sixNodeOneFaceCubicGcdFourLineToRootK
    (n : WithTop ℕ∞) :
    ContDiff ℝ n sixNodeOneFaceCubicGcdFourLineToRootK :=
  sixNodeOneFaceCubicGcdFourLineRootKLinearEquiv.contDiff

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- The signed one-face chart in four-line coordinates. -/
def oneFaceFourLineChart
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) :
    SixNodeOneFaceWeightChartSpace alpha :=
  d.oneFaceRootKChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
      (sixNodeOneFaceCubicGcdFourLineToRootK x)

@[simp]
theorem oneFaceFourLineChart_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed 0 =
      sixNodeOneFaceWeightChartOrigin alpha := by
  simp [oneFaceFourLineChart]

theorem oneFaceFourLineChart_contDiffAt_twelve
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 12
      (d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  have hout := d.oneFaceRootKChart_contDiffAt_twelve
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hinner : ContDiffAt ℝ 12
      sixNodeOneFaceCubicGcdFourLineToRootK 0 :=
    (contDiff_sixNodeOneFaceCubicGcdFourLineToRootK 12).contDiffAt
  have hout' : ContDiffAt ℝ 12
      (d.oneFaceRootKChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (sixNodeOneFaceCubicGcdFourLineToRootK 0) := by
    simpa only [sixNodeOneFaceCubicGcdFourLineToRootK_zero] using hout
  exact hout'.comp
    (f := sixNodeOneFaceCubicGcdFourLineToRootK) 0 hinner

/-- Exact invertible first jet of the signed one-face four-line chart. -/
noncomputable def oneFaceFourLineChartLinearEquiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    SixNodeCubicGcdFourLineSource ≃L[ℝ]
      SixNodeOneFaceWeightChartSpace alpha :=
  sixNodeOneFaceCubicGcdFourLineRootKLinearEquiv.trans
    (d.oneFaceRootKChartLinearEquiv
      hr₀r₁ hr₀r₂ hr₁r₂
        hlam hap hbaseAlpha hsum hdet henergy hfixed)

theorem hasFDerivAt_oneFaceFourLineChart_equiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    HasFDerivAt
      (d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (d.oneFaceFourLineChartLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂
          hlam hap hbaseAlpha hsum hdet henergy hfixed :
        SixNodeCubicGcdFourLineSource →L[ℝ]
          SixNodeOneFaceWeightChartSpace alpha) 0 := by
  have hout := d.hasFDerivAt_oneFaceRootKChart_equiv
    hr₀r₁ hr₀r₂ hr₁r₂
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hout' : HasFDerivAt
      (d.oneFaceRootKChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (d.oneFaceRootKChartLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂
          hlam hap hbaseAlpha hsum hdet henergy hfixed :
        SixNodeOneFaceCubicGcdRootKSource →L[ℝ]
          SixNodeOneFaceWeightChartSpace alpha)
      (sixNodeOneFaceCubicGcdFourLineToRootK 0) := by
    simpa only [sixNodeOneFaceCubicGcdFourLineToRootK_zero] using hout
  exact hout'.comp 0
    hasFDerivAt_sixNodeOneFaceCubicGcdFourLineToRootK

end SixNodeCubicGcdSplitRootData

end

end ProofProject
