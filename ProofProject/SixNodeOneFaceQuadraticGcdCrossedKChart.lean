module

public import ProofProject.SixNodeOneFacePKSignedStateChart
public import ProofProject.SixNodeQuadraticGcdCrossedCubicChartInverse

@[expose] public section


/-!
# Signed one-face crossed-root/`K` coordinates at a quadratic-gcd collision

The crossed incoming-cubic parameters give three regular coordinates. At a
one-face point only the linear coefficient of the recovered monic quadratic
is free; the constant coefficient is fixed by the deleted weight. Adjoining
that free coefficient and the signed missing amplitude gives an
five-dimensional chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

/-- Three crossed cubic parameters, one free quadratic coefficient, and the
signed missing amplitude. -/
abbrev SixNodeOneFaceQuadraticGcdCrossedKSource :=
  (SixNodeQuadraticGcdCrossedCubicParameter × ℝ) × ℝ

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- Centered crossed incoming-cubic coefficients, the free linear quadratic
coefficient, and the signed amplitude. -/
def oneFaceCrossedKStateMap
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    SixNodeOneFaceQuadraticGcdCrossedKSource →
      SixNodeOneFacePKSignedCoordinateSpace :=
  fun p ↦
    ((fun j ↦ d.crossedIncomingCoefficients p.1.1 j -
        d.crossedIncomingCoefficients 0 j, p.1.2), p.2)

@[simp]
theorem oneFaceCrossedKStateMap_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.oneFaceCrossedKStateMap 0 = 0 := by
  ext j <;> simp [oneFaceCrossedKStateMap]

/-- The block-diagonal first jet of the signed one-face crossed-root state
map. -/
noncomputable def oneFaceCrossedKStateLinearEquiv
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    SixNodeOneFaceQuadraticGcdCrossedKSource ≃L[ℝ]
      SixNodeOneFacePKSignedCoordinateSpace :=
  ((d.crossedIncomingCoefficientsLinearEquiv
      hr₀r₁ hr₀a hr₁a).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℝ)).prodCongr
          (ContinuousLinearEquiv.refl ℝ ℝ)

theorem hasFDerivAt_oneFaceCrossedKStateMap
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    HasFDerivAt d.oneFaceCrossedKStateMap
      (d.oneFaceCrossedKStateLinearEquiv hr₀r₁ hr₀a hr₁a :
        SixNodeOneFaceQuadraticGcdCrossedKSource →L[ℝ]
          SixNodeOneFacePKSignedCoordinateSpace) 0 := by
  have hcubic : HasFDerivAt
      (fun p : SixNodeOneFaceQuadraticGcdCrossedKSource ↦
        d.crossedIncomingCoefficients p.1.1 -
          d.crossedIncomingCoefficients 0)
      (d.crossedIncomingCoefficientsFDeriv.comp
        ((ContinuousLinearMap.fst ℝ
          SixNodeQuadraticGcdCrossedCubicParameter ℝ).comp
            (ContinuousLinearMap.fst ℝ
              (SixNodeQuadraticGcdCrossedCubicParameter × ℝ) ℝ))) 0 := by
    exact (d.hasFDerivAt_crossedIncomingCoefficients.comp
      (f := fun p : SixNodeOneFaceQuadraticGcdCrossedKSource ↦ p.1.1) 0
      ((ContinuousLinearMap.fst ℝ
        SixNodeQuadraticGcdCrossedCubicParameter ℝ).comp
          (ContinuousLinearMap.fst ℝ
            (SixNodeQuadraticGcdCrossedCubicParameter × ℝ) ℝ)).hasFDerivAt).sub_const _
  have hk : HasFDerivAt
      (fun p : SixNodeOneFaceQuadraticGcdCrossedKSource ↦ p.1.2)
      ((ContinuousLinearMap.snd ℝ
        SixNodeQuadraticGcdCrossedCubicParameter ℝ).comp
          (ContinuousLinearMap.fst ℝ
            (SixNodeQuadraticGcdCrossedCubicParameter × ℝ) ℝ)) 0 :=
    ((ContinuousLinearMap.snd ℝ
      SixNodeQuadraticGcdCrossedCubicParameter ℝ).comp
        (ContinuousLinearMap.fst ℝ
          (SixNodeQuadraticGcdCrossedCubicParameter × ℝ) ℝ)).hasFDerivAt
  have hx : HasFDerivAt
      (fun p : SixNodeOneFaceQuadraticGcdCrossedKSource ↦ p.2)
      (ContinuousLinearMap.snd ℝ
        (SixNodeQuadraticGcdCrossedCubicParameter × ℝ) ℝ) 0 :=
    (ContinuousLinearMap.snd ℝ
      (SixNodeQuadraticGcdCrossedCubicParameter × ℝ) ℝ).hasFDerivAt
  have hpair := (hcubic.prodMk hk).prodMk hx
  have hlinear :
      (d.oneFaceCrossedKStateLinearEquiv hr₀r₁ hr₀a hr₁a :
        SixNodeOneFaceQuadraticGcdCrossedKSource →L[ℝ]
          SixNodeOneFacePKSignedCoordinateSpace) =
      ((d.crossedIncomingCoefficientsFDeriv.comp
        ((ContinuousLinearMap.fst ℝ
          SixNodeQuadraticGcdCrossedCubicParameter ℝ).comp
            (ContinuousLinearMap.fst ℝ
              (SixNodeQuadraticGcdCrossedCubicParameter × ℝ) ℝ))).prod
        ((ContinuousLinearMap.snd ℝ
          SixNodeQuadraticGcdCrossedCubicParameter ℝ).comp
            (ContinuousLinearMap.fst ℝ
              (SixNodeQuadraticGcdCrossedCubicParameter × ℝ) ℝ))).prod
        (ContinuousLinearMap.snd ℝ
          (SixNodeQuadraticGcdCrossedCubicParameter × ℝ) ℝ) := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · apply Prod.ext
      · change
          (d.crossedIncomingCoefficientsLinearEquiv
            hr₀r₁ hr₀a hr₁a :
              SixNodeQuadraticGcdCrossedCubicParameter →L[ℝ]
                (Fin 3 → ℝ)) p.1.1 =
            d.crossedIncomingCoefficientsFDeriv p.1.1
        rw [d.crossedIncomingCoefficientsLinearEquiv_coe]
      · rfl
    · rfl
  rw [hlinear]
  exact hpair

theorem oneFaceCrossedKStateMap_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    ContDiffAt ℝ ⊤ d.oneFaceCrossedKStateMap 0 := by
  have hcubic : ContDiffAt ℝ ⊤
      (fun p : SixNodeOneFaceQuadraticGcdCrossedKSource ↦
        d.crossedIncomingCoefficients p.1.1 -
          d.crossedIncomingCoefficients 0) 0 :=
    (d.crossedIncomingCoefficients_contDiffAt.comp
      (f := fun p : SixNodeOneFaceQuadraticGcdCrossedKSource ↦ p.1.1)
        0 (by fun_prop)).sub contDiffAt_const
  exact (hcubic.prodMk (by fun_prop)).prodMk (by fun_prop)

/-- Crossed-root parameters expressed in the signed one-face weight
chart. -/
noncomputable def oneFaceCrossedKChart
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (p : SixNodeOneFaceQuadraticGcdCrossedKSource) :
    SixNodeOneFaceWeightChartSpace alpha :=
  sixNodeOneFacePKSignedCoordinateInverse
    hlam hap hbaseAlpha hsum hdet henergy hfixed
      (d.oneFaceCrossedKStateMap p)

@[simp]
theorem oneFaceCrossedKChart_zero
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
    d.oneFaceCrossedKChart
      hlam hap hbaseAlpha hsum hdet henergy hfixed 0 =
        sixNodeOneFaceWeightChartOrigin alpha := by
  simp [oneFaceCrossedKChart]

theorem oneFaceCrossedKChart_contDiffAt_twelve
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
      (d.oneFaceCrossedKChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  have hout := contDiffAt_sixNodeOneFacePKSignedCoordinateInverse_twelve
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have hout' : ContDiffAt ℝ 12
      (sixNodeOneFacePKSignedCoordinateInverse
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (d.oneFaceCrossedKStateMap 0) := by
    simpa only [d.oneFaceCrossedKStateMap_zero] using hout
  exact hout'.comp 0
    (d.oneFaceCrossedKStateMap_contDiffAt.of_le (by norm_num))

/-- The signed `(P,K,x)` map reads back the prescribed crossed state near
the origin. -/
theorem eventually_oneFacePKSignedCoordinateMap_oneFaceCrossedKChart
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
    ∀ᶠ p : SixNodeOneFaceQuadraticGcdCrossedKSource in nhds 0,
      sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot
          (d.oneFaceCrossedKChart
            hlam hap hbaseAlpha hsum hdet henergy hfixed p) =
        d.oneFaceCrossedKStateMap p := by
  have hright := eventually_sixNodeOneFacePKSignedCoordinateMap_inverse
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have ht : Tendsto d.oneFaceCrossedKStateMap (nhds 0) (nhds 0) := by
    simpa only [d.oneFaceCrossedKStateMap_zero] using
      d.oneFaceCrossedKStateMap_contDiffAt.continuousAt.tendsto
  simpa only [oneFaceCrossedKChart] using ht.eventually hright

/-- Exact first jet of the signed one-face crossed-root chart. -/
noncomputable def oneFaceCrossedKChartLinearEquiv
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
    SixNodeOneFaceQuadraticGcdCrossedKSource ≃L[ℝ]
      SixNodeOneFaceWeightChartSpace alpha :=
  (d.oneFaceCrossedKStateLinearEquiv hr₀r₁ hr₀a hr₁a).trans
    (sixNodeOneFacePKSignedCoordinateLinearEquiv
      hlam hap hbaseAlpha hsum hdet henergy hfixed).symm

theorem hasFDerivAt_oneFaceCrossedKChart_equiv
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
      (d.oneFaceCrossedKChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (d.oneFaceCrossedKChartLinearEquiv
        hr₀r₁ hr₀a hr₁a
          hlam hap hbaseAlpha hsum hdet henergy hfixed :
        SixNodeOneFaceQuadraticGcdCrossedKSource →L[ℝ]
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
      (d.oneFaceCrossedKStateMap 0) := by
    simpa only [d.oneFaceCrossedKStateMap_zero] using hinv
  exact hinv'.comp 0
    (d.hasFDerivAt_oneFaceCrossedKStateMap hr₀r₁ hr₀a hr₁a)

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
