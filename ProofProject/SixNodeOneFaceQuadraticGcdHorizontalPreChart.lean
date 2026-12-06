module

public import ProofProject.SixNodeOneFaceQuadraticGcdCrossedKChart
public import ProofProject.PrimaryNormalStraightening

@[expose] public section


/-!
# Preliminary horizontal chart for a one-face quadratic-gcd collision

The coordinate order is `((((k,x),u),v),z)`: `k` is the free linear
coefficient of the recovered quadratic, `x` is the signed missing amplitude,
`u,v` are the crossed Morse-root parameters, and `z` translates the simple
incoming root.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

/-- Reorder the signed crossed-root source into the generic horizontal
normal-crossing coordinate convention. -/
noncomputable def sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv :
    SixNodeOneFaceQuadraticGcdCrossedKSource ≃L[ℝ]
      HorizontalNormalCrossingCoord ℝ :=
  ({
    toFun := fun p ↦
      ((((p.1.2, p.2), p.1.1.1.1), p.1.1.1.2), p.1.1.2)
    invFun := fun q ↦
      ((((q.1.1.2, q.1.2), q.2), q.1.1.1.1), q.1.1.1.2)
    left_inv := by
      intro p
      rcases p with ⟨⟨⟨⟨u, v⟩, z⟩, k⟩, x⟩
      rfl
    right_inv := by
      intro q
      rcases q with ⟨⟨⟨⟨k, x⟩, u⟩, v⟩, z⟩
      rfl
    map_add' := by intro p q; ext <;> simp
    map_smul' := by intro c p; ext <;> simp
  } : SixNodeOneFaceQuadraticGcdCrossedKSource ≃ₗ[ℝ]
      HorizontalNormalCrossingCoord ℝ).toContinuousLinearEquiv

@[simp]
theorem sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv_apply
    (p : SixNodeOneFaceQuadraticGcdCrossedKSource) :
    sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv p =
      ((((p.1.2, p.2), p.1.1.1.1), p.1.1.1.2), p.1.1.2) := rfl

@[simp]
theorem sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv_symm_apply
    (q : HorizontalNormalCrossingCoord ℝ) :
    sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm q =
      ((((q.1.1.2, q.1.2), q.2), q.1.1.1.1), q.1.1.1.2) := rfl

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- The signed crossed-root parametrization, reordered as the inverse of the
generic preliminary chart. -/
noncomputable def oneFaceHorizontalPreInverse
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
    HorizontalNormalCrossingCoord ℝ →
      SixNodeOneFaceWeightChartSpace alpha :=
  fun q ↦ d.oneFaceCrossedKChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
      (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm q)

@[simp]
theorem oneFaceHorizontalPreInverse_zero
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
    d.oneFaceHorizontalPreInverse
      hlam hap hbaseAlpha hsum hdet henergy hfixed 0 =
        sixNodeOneFaceWeightChartOrigin alpha := by
  change d.oneFaceCrossedKChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
      (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm 0) = _
  rw [map_zero]
  exact d.oneFaceCrossedKChart_zero
    hlam hap hbaseAlpha hsum hdet henergy hfixed

/-- Invertible first jet of the reordered inverse chart. -/
noncomputable def oneFaceHorizontalPreInverseLinearEquiv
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
    HorizontalNormalCrossingCoord ℝ ≃L[ℝ]
      SixNodeOneFaceWeightChartSpace alpha :=
  sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm.trans
    (d.oneFaceCrossedKChartLinearEquiv hr₀r₁ hr₀a hr₁a
      hlam hap hbaseAlpha hsum hdet henergy hfixed)

theorem hasFDerivAt_oneFaceHorizontalPreInverse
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
    HasFDerivAt
      (d.oneFaceHorizontalPreInverse
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (d.oneFaceHorizontalPreInverseLinearEquiv hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed :
          HorizontalNormalCrossingCoord ℝ →L[ℝ]
            SixNodeOneFaceWeightChartSpace alpha) 0 := by
  have hinner : HasFDerivAt
      (fun q : HorizontalNormalCrossingCoord ℝ ↦
        sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm q)
      (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm :
        HorizontalNormalCrossingCoord ℝ →L[ℝ]
          SixNodeOneFaceQuadraticGcdCrossedKSource) 0 :=
    sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm.hasFDerivAt
  have houter := d.hasFDerivAt_oneFaceCrossedKChart_equiv
    hr₀r₁ hr₀a hr₁a
      hlam hap hbaseAlpha hsum hdet henergy hfixed
  have houter' : HasFDerivAt
      (d.oneFaceCrossedKChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (d.oneFaceCrossedKChartLinearEquiv hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed :
          SixNodeOneFaceQuadraticGcdCrossedKSource →L[ℝ]
            SixNodeOneFaceWeightChartSpace alpha)
      (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm 0) := by
    simpa only [map_zero] using houter
  exact houter'.comp 0 hinner

theorem oneFaceHorizontalPreInverse_contDiffAt_twelve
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
    ContDiffAt ℝ 12
      (d.oneFaceHorizontalPreInverse
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  have houter : ContDiffAt ℝ 12
      (d.oneFaceCrossedKChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm 0) := by
    simpa only [map_zero] using
      d.oneFaceCrossedKChart_contDiffAt_twelve
        hlam hap hbaseAlpha hsum hdet henergy hfixed
  exact houter.comp 0
    sixNodeOneFaceQuadraticGcdHorizontalCoordEquiv.symm.contDiff.contDiffAt

/-- The chosen total local inverse of the signed crossed-root
parametrization. -/
noncomputable def oneFaceHorizontalPreChart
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
    SixNodeOneFaceWeightChartSpace alpha →
      HorizontalNormalCrossingCoord ℝ :=
  (d.oneFaceHorizontalPreInverse_contDiffAt_twelve
      hlam hap hbaseAlpha hsum hdet henergy hfixed).localInverse
    (d.hasFDerivAt_oneFaceHorizontalPreInverse hr₀r₁ hr₀a hr₁a
      hlam hap hbaseAlpha hsum hdet henergy hfixed) (by norm_num)

@[simp]
theorem oneFaceHorizontalPreChart_origin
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
    d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
      hlam hap hbaseAlpha hsum hdet henergy hfixed
        (sixNodeOneFaceWeightChartOrigin alpha) = 0 := by
  have h := (d.oneFaceHorizontalPreInverse_contDiffAt_twelve
    hlam hap hbaseAlpha hsum hdet henergy hfixed).localInverse_apply_image
      (d.hasFDerivAt_oneFaceHorizontalPreInverse hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed) (by norm_num)
  simpa only [oneFaceHorizontalPreChart,
    d.oneFaceHorizontalPreInverse_zero
      hlam hap hbaseAlpha hsum hdet henergy hfixed] using h

theorem oneFaceHorizontalPreChart_contDiffAt_eight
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
    ContDiffAt ℝ 8
      (d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  have h := (d.oneFaceHorizontalPreInverse_contDiffAt_twelve
    hlam hap hbaseAlpha hsum hdet henergy hfixed).to_localInverse
      (d.hasFDerivAt_oneFaceHorizontalPreInverse hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed) (by norm_num)
  have h8 := h.of_le (by norm_num : (8 : WithTop ℕ∞) ≤ 12)
  simpa only [oneFaceHorizontalPreChart,
    d.oneFaceHorizontalPreInverse_zero
      hlam hap hbaseAlpha hsum hdet henergy hfixed] using h8

theorem hasFDerivAt_oneFaceHorizontalPreChart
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
    HasFDerivAt
      (d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      ((d.oneFaceHorizontalPreInverseLinearEquiv hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed).symm :
          SixNodeOneFaceWeightChartSpace alpha →L[ℝ]
            HorizontalNormalCrossingCoord ℝ)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  have hstrict := (d.oneFaceHorizontalPreInverse_contDiffAt_twelve
    hlam hap hbaseAlpha hsum hdet henergy hfixed).hasStrictFDerivAt'
      (d.hasFDerivAt_oneFaceHorizontalPreInverse hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed) (by norm_num)
  have hinv := hstrict.to_localInverse.hasFDerivAt
  change HasFDerivAt
    (hstrict.localInverse
      (d.oneFaceHorizontalPreInverse
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (d.oneFaceHorizontalPreInverseLinearEquiv hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0)
    ((d.oneFaceHorizontalPreInverseLinearEquiv hr₀r₁ hr₀a hr₁a
      hlam hap hbaseAlpha hsum hdet henergy hfixed).symm :
        SixNodeOneFaceWeightChartSpace alpha →L[ℝ]
          HorizontalNormalCrossingCoord ℝ)
    (sixNodeOneFaceWeightChartOrigin alpha)
  simpa only [d.oneFaceHorizontalPreInverse_zero
    hlam hap hbaseAlpha hsum hdet henergy hfixed] using hinv

theorem eventually_oneFaceHorizontalPreChart_preInverse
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
    ∀ᶠ q : HorizontalNormalCrossingCoord ℝ in nhds 0,
      d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
          hlam hap hbaseAlpha hsum hdet henergy hfixed
          (d.oneFaceHorizontalPreInverse
            hlam hap hbaseAlpha hsum hdet henergy hfixed q) = q := by
  have hstrict := (d.oneFaceHorizontalPreInverse_contDiffAt_twelve
    hlam hap hbaseAlpha hsum hdet henergy hfixed).hasStrictFDerivAt'
      (d.hasFDerivAt_oneFaceHorizontalPreInverse hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed) (by norm_num)
  simpa only [oneFaceHorizontalPreChart, ContDiffAt.localInverse] using
    hstrict.eventually_left_inverse

theorem eventually_oneFaceHorizontalPreInverse_preChart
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
      d.oneFaceHorizontalPreInverse
          hlam hap hbaseAlpha hsum hdet henergy hfixed
          (d.oneFaceHorizontalPreChart hr₀r₁ hr₀a hr₁a
            hlam hap hbaseAlpha hsum hdet henergy hfixed x) = x := by
  have hstrict := (d.oneFaceHorizontalPreInverse_contDiffAt_twelve
    hlam hap hbaseAlpha hsum hdet henergy hfixed).hasStrictFDerivAt'
      (d.hasFDerivAt_oneFaceHorizontalPreInverse hr₀r₁ hr₀a hr₁a
        hlam hap hbaseAlpha hsum hdet henergy hfixed) (by norm_num)
  simpa only [oneFaceHorizontalPreChart, ContDiffAt.localInverse,
    d.oneFaceHorizontalPreInverse_zero
      hlam hap hbaseAlpha hsum hdet henergy hfixed] using
    hstrict.eventually_right_inverse

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
