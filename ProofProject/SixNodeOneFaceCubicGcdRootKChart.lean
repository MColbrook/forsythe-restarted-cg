module

public import ProofProject.SixNodeOneFacePKSignedStateChart
public import ProofProject.SixNodeCubicGcdPositiveRootChart

@[expose] public section


/-!
# Signed one-face root/`K` coordinates at a cubic-gcd collision

The three signed Morse-root parameters determine the incoming cubic. On a
one-face chart only the linear coefficient of the recovered quadratic is
free; its constant coefficient is fixed by the missing squared amplitude.
Together with that signed amplitude these are five regular source
coordinates. Composing with the signed `(P,K,x)` inverse gives an one-face weight chart through a fully tied cubic.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

/-- Three signed roots, one free quadratic coefficient, and the missing
signed amplitude. -/
abbrev SixNodeOneFaceCubicGcdRootKSource :=
  ((Fin 3 → ℝ) × ℝ) × ℝ

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Centered cubic coefficients, the free linear quadratic coefficient,
and the signed amplitude. -/
def oneFaceRootKStateMap
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    SixNodeOneFaceCubicGcdRootKSource →
      SixNodeOneFacePKSignedCoordinateSpace :=
  fun p ↦ ((d.positiveCubicCoefficientMap p.1.1, p.1.2), p.2)

@[simp]
theorem oneFaceRootKStateMap_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    d.oneFaceRootKStateMap 0 = 0 := by
  simp [oneFaceRootKStateMap]

/-- The block-diagonal first jet of the signed one-face root/`K` state map. -/
noncomputable def oneFaceRootKStateLinearEquiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂) :
    SixNodeOneFaceCubicGcdRootKSource ≃L[ℝ]
      SixNodeOneFacePKSignedCoordinateSpace :=
  ((d.positiveCubicCoefficientLinearEquiv
      hr₀r₁ hr₀r₂ hr₁r₂).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℝ)).prodCongr
          (ContinuousLinearEquiv.refl ℝ ℝ)

theorem hasFDerivAt_oneFaceRootKStateMap
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂) :
    HasFDerivAt d.oneFaceRootKStateMap
      (d.oneFaceRootKStateLinearEquiv hr₀r₁ hr₀r₂ hr₁r₂ :
        SixNodeOneFaceCubicGcdRootKSource →L[ℝ]
          SixNodeOneFacePKSignedCoordinateSpace) 0 := by
  have hq : HasFDerivAt
      (fun p : SixNodeOneFaceCubicGcdRootKSource ↦
        d.positiveCubicCoefficientMap p.1.1)
      (d.positiveCubicCoefficientFDeriv.comp
        ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp
          (ContinuousLinearMap.fst ℝ ((Fin 3 → ℝ) × ℝ) ℝ))) 0 :=
    d.hasFDerivAt_positiveCubicCoefficientMap.comp
      (f := fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.1.1) 0
      ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ ((Fin 3 → ℝ) × ℝ) ℝ)).hasFDerivAt
  have hk : HasFDerivAt
      (fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.1.2)
      ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ ((Fin 3 → ℝ) × ℝ) ℝ)) 0 :=
    ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ ((Fin 3 → ℝ) × ℝ) ℝ)).hasFDerivAt
  have hx : HasFDerivAt
      (fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.2)
      (ContinuousLinearMap.snd ℝ ((Fin 3 → ℝ) × ℝ) ℝ) 0 :=
    (ContinuousLinearMap.snd ℝ ((Fin 3 → ℝ) × ℝ) ℝ).hasFDerivAt
  have hpair := (hq.prodMk hk).prodMk hx
  have hlinear :
      (d.oneFaceRootKStateLinearEquiv hr₀r₁ hr₀r₂ hr₁r₂ :
        SixNodeOneFaceCubicGcdRootKSource →L[ℝ]
          SixNodeOneFacePKSignedCoordinateSpace) =
      ((d.positiveCubicCoefficientFDeriv.comp
          ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp
            (ContinuousLinearMap.fst ℝ ((Fin 3 → ℝ) × ℝ) ℝ))).prod
        ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
          (ContinuousLinearMap.fst ℝ ((Fin 3 → ℝ) × ℝ) ℝ))).prod
        (ContinuousLinearMap.snd ℝ ((Fin 3 → ℝ) × ℝ) ℝ) := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · apply Prod.ext
      · change
          (d.positiveCubicCoefficientLinearEquiv
            hr₀r₁ hr₀r₂ hr₁r₂ :
              (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) p.1.1 =
            d.positiveCubicCoefficientFDeriv p.1.1
        rw [d.positiveCubicCoefficientLinearEquiv_coe]
      · rfl
    · rfl
  rw [hlinear]
  exact hpair

theorem oneFaceRootKStateMap_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    ContDiffAt ℝ ⊤ d.oneFaceRootKStateMap 0 := by
  have hq : ContDiffAt ℝ ⊤
      (fun p : SixNodeOneFaceCubicGcdRootKSource ↦
        d.positiveCubicCoefficientMap p.1.1) 0 :=
    d.positiveCubicCoefficientMap_contDiffAt.comp
      (f := fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.1.1) 0
      (by fun_prop)
  have hk : ContDiffAt ℝ ⊤
      (fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.1.2) 0 := by
    fun_prop
  have hx : ContDiffAt ℝ ⊤
      (fun p : SixNodeOneFaceCubicGcdRootKSource ↦ p.2) 0 := by
    fun_prop
  exact (hq.prodMk hk).prodMk hx

/-- Root/`K` parameters expressed in the signed one-face chart. -/
noncomputable def oneFaceRootKChart
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base))
    (p : SixNodeOneFaceCubicGcdRootKSource) :
    SixNodeOneFaceWeightChartSpace alpha :=
  sixNodeOneFacePKSignedCoordinateInverse
    hlam hap hbaseAlpha hsum hdet henergy hfixed
      (d.oneFaceRootKStateMap p)

@[simp]
theorem oneFaceRootKChart_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    d.oneFaceRootKChart hlam hap hbaseAlpha hsum hdet henergy hfixed 0 =
      sixNodeOneFaceWeightChartOrigin alpha := by
  simp [oneFaceRootKChart]

theorem oneFaceRootKChart_contDiffAt_twelve
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 12
      (d.oneFaceRootKChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  have hout := contDiffAt_sixNodeOneFacePKSignedCoordinateInverse_twelve
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hout' : ContDiffAt ℝ 12
      (sixNodeOneFacePKSignedCoordinateInverse
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (d.oneFaceRootKStateMap 0) := by
    simpa only [d.oneFaceRootKStateMap_zero] using hout
  exact hout'.comp 0
    (d.oneFaceRootKStateMap_contDiffAt.of_le (by norm_num))

/-- The signed `(P,K,x)` map reads back the prescribed root/`K` state near
the origin. -/
theorem eventually_oneFacePKSignedCoordinateMap_oneFaceRootKChart
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p : SixNodeOneFaceCubicGcdRootKSource in nhds 0,
      sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot
          (d.oneFaceRootKChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed p) =
        d.oneFaceRootKStateMap p := by
  have hright := eventually_sixNodeOneFacePKSignedCoordinateMap_inverse
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have ht : Tendsto d.oneFaceRootKStateMap (nhds 0) (nhds 0) := by
    simpa only [d.oneFaceRootKStateMap_zero] using
      d.oneFaceRootKStateMap_contDiffAt.continuousAt.tendsto
  simpa only [oneFaceRootKChart] using ht.eventually hright

/-- Exact first jet of the signed one-face root/`K` chart. -/
noncomputable def oneFaceRootKChartLinearEquiv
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
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    SixNodeOneFaceCubicGcdRootKSource ≃L[ℝ]
      SixNodeOneFaceWeightChartSpace alpha :=
  (d.oneFaceRootKStateLinearEquiv hr₀r₁ hr₀r₂ hr₁r₂).trans
    (sixNodeOneFacePKSignedCoordinateLinearEquiv
      hlam hap hbaseAlpha hsum hdet henergy hfixed).symm

theorem hasFDerivAt_oneFaceRootKChart_equiv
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
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    HasFDerivAt
      (d.oneFaceRootKChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (d.oneFaceRootKChartLinearEquiv
        hr₀r₁ hr₀r₂ hr₁r₂
          hlam hap hbaseAlpha hsum hdet henergy hfixed :
        SixNodeOneFaceCubicGcdRootKSource →L[ℝ]
          SixNodeOneFaceWeightChartSpace alpha) 0 := by
  have hinv := hasFDerivAt_sixNodeOneFacePKSignedCoordinateInverse
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hinv' : HasFDerivAt
      (sixNodeOneFacePKSignedCoordinateInverse
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      ((sixNodeOneFacePKSignedCoordinateLinearEquiv
        hlam hap hbaseAlpha hsum hdet henergy hfixed).symm :
          SixNodeOneFacePKSignedCoordinateSpace →L[ℝ]
            SixNodeOneFaceWeightChartSpace alpha)
      (d.oneFaceRootKStateMap 0) := by
    simpa only [d.oneFaceRootKStateMap_zero] using hinv
  exact hinv'.comp 0
    (d.hasFDerivAt_oneFaceRootKStateMap hr₀r₁ hr₀r₂ hr₁r₂)

end SixNodeCubicGcdSplitRootData

end

end ProofProject
