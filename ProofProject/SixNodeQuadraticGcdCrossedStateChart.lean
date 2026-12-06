module

public import ProofProject.SixNodeQuadraticGcdCrossedCubicChartInverse
public import ProofProject.SixNodeQuadraticGcdCubicStateChart

@[expose] public section


/-!
# The crossed cubic chart on the full signed-endpoint state

The two signed endpoint amplitudes are carried unchanged. The remaining
three coordinates are the crossed incoming-cubic parameters `(u,v,z)`.
This module gives the centered crossed coefficient map, its local inverse,
and its composition with the collision-safe actual cubic-state chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

/-- Two signed amplitudes followed by the three crossed cubic parameters. -/
abbrev SixNodeQuadraticGcdCrossedStateSource :=
  (ℝ × ℝ) × SixNodeQuadraticGcdCrossedCubicParameter

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- The crossed incoming-cubic coefficient map, centered at the collision,
with the two signed amplitudes adjoined unchanged. -/
def crossedCubicStateMap
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    SixNodeQuadraticGcdCrossedStateSource →
      SixNodeQuadraticGcdCubicStateTarget :=
  fun p ↦ (p.1, fun j ↦
    d.crossedIncomingCoefficients p.2 j -
      d.crossedIncomingCoefficients 0 j)

@[simp]
theorem crossedCubicStateMap_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.crossedCubicStateMap 0 = 0 := by
  apply Prod.ext
  · rfl
  · funext j
    simp [crossedCubicStateMap]

/-- The block-diagonal invertible first jet of the crossed state map. -/
noncomputable def crossedCubicStateLinearEquiv
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    SixNodeQuadraticGcdCrossedStateSource ≃L[ℝ]
      SixNodeQuadraticGcdCubicStateTarget :=
  (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr
    (d.crossedIncomingCoefficientsLinearEquiv hr₀r₁ hr₀a hr₁a)

theorem crossedCubicStateLinearEquiv_coe
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    (d.crossedCubicStateLinearEquiv hr₀r₁ hr₀a hr₁a :
      SixNodeQuadraticGcdCrossedStateSource →L[ℝ]
        SixNodeQuadraticGcdCubicStateTarget) =
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ)
          SixNodeQuadraticGcdCrossedCubicParameter).prod
        (d.crossedIncomingCoefficientsFDeriv.comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ)
            SixNodeQuadraticGcdCrossedCubicParameter)) := by
  apply ContinuousLinearMap.ext
  intro p
  apply Prod.ext
  · rfl
  · change
      (d.crossedIncomingCoefficientsLinearEquiv hr₀r₁ hr₀a hr₁a :
        SixNodeQuadraticGcdCrossedCubicParameter →L[ℝ] (Fin 3 → ℝ)) p.2 =
      d.crossedIncomingCoefficientsFDeriv p.2
    rw [d.crossedIncomingCoefficientsLinearEquiv_coe]

/-- Exact derivative of the centered crossed state map. -/
theorem hasFDerivAt_crossedCubicStateMap
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    HasFDerivAt d.crossedCubicStateMap
      (d.crossedCubicStateLinearEquiv hr₀r₁ hr₀a hr₁a :
        SixNodeQuadraticGcdCrossedStateSource →L[ℝ]
          SixNodeQuadraticGcdCubicStateTarget) 0 := by
  have hamp : HasFDerivAt
      (fun p : SixNodeQuadraticGcdCrossedStateSource ↦ p.1)
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ)
        SixNodeQuadraticGcdCrossedCubicParameter) 0 :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ)
      SixNodeQuadraticGcdCrossedCubicParameter).hasFDerivAt
  have hcoeffRaw : HasFDerivAt
      (fun q ↦ d.crossedIncomingCoefficients q -
        d.crossedIncomingCoefficients 0)
      d.crossedIncomingCoefficientsFDeriv 0 :=
    (d.hasFDerivAt_crossedIncomingCoefficients).sub_const
      (d.crossedIncomingCoefficients 0)
  have hcoeff : HasFDerivAt
      (fun p : SixNodeQuadraticGcdCrossedStateSource ↦
        d.crossedIncomingCoefficients p.2 -
          d.crossedIncomingCoefficients 0)
      (d.crossedIncomingCoefficientsFDeriv.comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ)
          SixNodeQuadraticGcdCrossedCubicParameter)) 0 := by
    exact hcoeffRaw.comp
      (f := fun p : SixNodeQuadraticGcdCrossedStateSource ↦ p.2) 0
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ)
        SixNodeQuadraticGcdCrossedCubicParameter).hasFDerivAt
  have hpair := hamp.prodMk hcoeff
  rw [d.crossedCubicStateLinearEquiv_coe]
  change HasFDerivAt
    (fun p : SixNodeQuadraticGcdCrossedStateSource ↦
      (p.1, d.crossedIncomingCoefficients p.2 -
        d.crossedIncomingCoefficients 0)) _ 0
  exact hpair

/-- Smoothness of the centered crossed state map. -/
theorem crossedCubicStateMap_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    ContDiffAt ℝ ⊤ d.crossedCubicStateMap 0 := by
  have hcoeff : ContDiffAt ℝ ⊤
      (fun p : SixNodeQuadraticGcdCrossedStateSource ↦
        d.crossedIncomingCoefficients p.2 -
          d.crossedIncomingCoefficients 0) 0 := by
    have hsnd : ContDiffAt ℝ ⊤
        (fun p : SixNodeQuadraticGcdCrossedStateSource ↦ p.2) 0 := by
      fun_prop
    have hcomp : ContDiffAt ℝ ⊤
        (fun p : SixNodeQuadraticGcdCrossedStateSource ↦
          d.crossedIncomingCoefficients p.2) 0 := by
      exact d.crossedIncomingCoefficients_contDiffAt.comp
        (f := fun p : SixNodeQuadraticGcdCrossedStateSource ↦ p.2) 0 hsnd
    exact hcomp.sub contDiffAt_const
  exact (by fun_prop : ContDiffAt ℝ ⊤
    (fun p : SixNodeQuadraticGcdCrossedStateSource ↦ p.1) 0).prodMk hcoeff

/-- A total-function local inverse of the centered crossed state map. -/
noncomputable def crossedCubicStateInverse
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    SixNodeQuadraticGcdCubicStateTarget →
      SixNodeQuadraticGcdCrossedStateSource :=
  d.crossedCubicStateMap_contDiffAt.localInverse
    (d.hasFDerivAt_crossedCubicStateMap hr₀r₁ hr₀a hr₁a)
      (by simp)

@[simp]
theorem crossedCubicStateInverse_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    d.crossedCubicStateInverse hr₀r₁ hr₀a hr₁a 0 = 0 := by
  have h := d.crossedCubicStateMap_contDiffAt.localInverse_apply_image
    (d.hasFDerivAt_crossedCubicStateMap hr₀r₁ hr₀a hr₁a)
      (by simp)
  simpa only [crossedCubicStateInverse, d.crossedCubicStateMap_zero] using h

/-- The crossed state inverse is `C⁸` at the collision. -/
theorem crossedCubicStateInverse_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    ContDiffAt ℝ 8
      (d.crossedCubicStateInverse hr₀r₁ hr₀a hr₁a) 0 := by
  have h := d.crossedCubicStateMap_contDiffAt.to_localInverse
    (d.hasFDerivAt_crossedCubicStateMap hr₀r₁ hr₀a hr₁a)
      (by simp)
  have h8 := h.of_le (by norm_num : (8 : WithTop ℕ∞) ≤ ⊤)
  simpa only [crossedCubicStateInverse, d.crossedCubicStateMap_zero] using h8

/-- The chosen total inverse is a left inverse of the crossed
state map near the collision. -/
theorem eventually_crossedCubicStateInverse_crossedCubicStateMap
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    ∀ᶠ p : SixNodeQuadraticGcdCrossedStateSource in nhds 0,
      d.crossedCubicStateInverse hr₀r₁ hr₀a hr₁a
          (d.crossedCubicStateMap p) = p := by
  have hstrict := d.crossedCubicStateMap_contDiffAt.hasStrictFDerivAt'
    (d.hasFDerivAt_crossedCubicStateMap hr₀r₁ hr₀a hr₁a)
      (by simp)
  simpa only [crossedCubicStateInverse, ContDiffAt.localInverse] using
    hstrict.eventually_left_inverse

/-- The chosen total inverse is also a right inverse near the
centered cubic-state origin. -/
theorem eventually_crossedCubicStateMap_crossedCubicStateInverse
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    ∀ᶠ q : SixNodeQuadraticGcdCubicStateTarget in nhds 0,
      d.crossedCubicStateMap
          (d.crossedCubicStateInverse hr₀r₁ hr₀a hr₁a q) = q := by
  have hstrict := d.crossedCubicStateMap_contDiffAt.hasStrictFDerivAt'
    (d.hasFDerivAt_crossedCubicStateMap hr₀r₁ hr₀a hr₁a)
      (by simp)
  have h := hstrict.eventually_right_inverse
  rw [d.crossedCubicStateMap_zero] at h
  simpa only [crossedCubicStateInverse, ContDiffAt.localInverse] using h

/-- Exact inverse derivative of the crossed state inverse. -/
theorem hasFDerivAt_crossedCubicStateInverse
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a) :
    HasFDerivAt
      (d.crossedCubicStateInverse hr₀r₁ hr₀a hr₁a)
      ((d.crossedCubicStateLinearEquiv hr₀r₁ hr₀a hr₁a).symm :
        SixNodeQuadraticGcdCubicStateTarget →L[ℝ]
          SixNodeQuadraticGcdCrossedStateSource) 0 := by
  have hstrict := d.crossedCubicStateMap_contDiffAt.hasStrictFDerivAt'
    (d.hasFDerivAt_crossedCubicStateMap hr₀r₁ hr₀a hr₁a)
      (by simp)
  have hinv := hstrict.to_localInverse.hasFDerivAt
  change HasFDerivAt
    (hstrict.localInverse d.crossedCubicStateMap
      (d.crossedCubicStateLinearEquiv hr₀r₁ hr₀a hr₁a) 0)
    ((d.crossedCubicStateLinearEquiv hr₀r₁ hr₀a hr₁a).symm :
      SixNodeQuadraticGcdCubicStateTarget →L[ℝ]
        SixNodeQuadraticGcdCrossedStateSource) 0
  simpa only [d.crossedCubicStateMap_zero] using hinv

/-- The actual signed source expressed in crossed state coordinates. -/
def crossedActualSourceChart
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeQuadraticGcdCrossedStateSource :=
  fun p ↦ d.crossedCubicStateInverse hr₀r₁ hr₀a hr₁a
    (sixNodeQuadraticGcdCubicStateMap lam base gamma beta pivot p)

@[simp]
theorem crossedActualSourceChart_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot 0 = 0 := by
  simp [crossedActualSourceChart]

/-- Reading the centered crossed state of the actual-source chart recovers
the signed amplitudes and incoming-cubic coefficients near the
collision. -/
theorem eventually_crossedCubicStateMap_crossedActualSourceChart
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    ∀ᶠ p : SixNodeSignedEndpointParameterizedSource gamma beta in nhds 0,
      d.crossedCubicStateMap
          (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
            lam base gamma beta pivot p) =
        sixNodeQuadraticGcdCubicStateMap
          lam base gamma beta pivot p := by
  have hright := d.eventually_crossedCubicStateMap_crossedCubicStateInverse
    hr₀r₁ hr₀a hr₁a
  have ht : Tendsto
      (sixNodeQuadraticGcdCubicStateMap lam base gamma beta pivot)
      (nhds 0) (nhds 0) := by
    have h := (contDiffAt_sixNodeQuadraticGcdCubicStateMap
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hdet).continuousAt.tendsto
    simpa only [sixNodeQuadraticGcdCubicStateMap_zero] using h
  have hpull := ht.eventually hright
  simpa only [crossedActualSourceChart] using hpull

/-- The displayed first derivative of the actual source expressed in
crossed coordinates. -/
noncomputable def crossedActualSourceFDeriv
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    SixNodeSignedEndpointParameterizedSource gamma beta →L[ℝ]
      SixNodeQuadraticGcdCrossedStateSource :=
  ((d.crossedCubicStateLinearEquiv hr₀r₁ hr₀a hr₁a).symm :
      SixNodeQuadraticGcdCubicStateTarget →L[ℝ]
        SixNodeQuadraticGcdCrossedStateSource).comp
    (sixNodeQuadraticGcdCubicStateLinearEquiv
      hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed :
        SixNodeSignedEndpointParameterizedSource gamma beta →L[ℝ]
          SixNodeQuadraticGcdCubicStateTarget)

/-- The displayed first derivative is an equivalence.  Constructing it
from the actual composite continuous linear map keeps all product-space
instances definitionally aligned with the chain rule. -/
noncomputable def crossedActualSourceLinearEquiv
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    SixNodeSignedEndpointParameterizedSource gamma beta ≃L[ℝ]
      SixNodeQuadraticGcdCrossedStateSource := by
  let L := d.crossedActualSourceFDeriv hr₀r₁ hr₀a hr₁a
    hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed
  have hbij : Function.Bijective L := by
    constructor
    · intro x y hxy
      apply (sixNodeQuadraticGcdCubicStateLinearEquiv
        hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed).injective
      have hc := congrArg
        (fun z ↦ d.crossedCubicStateLinearEquiv hr₀r₁ hr₀a hr₁a z) hxy
      simpa only [L, crossedActualSourceFDeriv,
        ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_apply,
        (d.crossedCubicStateLinearEquiv hr₀r₁ hr₀a hr₁a).apply_symm_apply]
          using hc
    · intro y
      refine ⟨(sixNodeQuadraticGcdCubicStateLinearEquiv
        hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed).symm
          (d.crossedCubicStateLinearEquiv hr₀r₁ hr₀a hr₁a y), ?_⟩
      simp only [L, crossedActualSourceFDeriv,
        ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_apply,
        ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.symm_apply_apply]
  exact (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv

theorem crossedActualSourceLinearEquiv_coe
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    (d.crossedActualSourceLinearEquiv hr₀r₁ hr₀a hr₁a
        hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed :
      SixNodeSignedEndpointParameterizedSource gamma beta →L[ℝ]
        SixNodeQuadraticGcdCrossedStateSource) =
      d.crossedActualSourceFDeriv hr₀r₁ hr₀a hr₁a
        hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed := by
  rfl

/-- Exact derivative of the actual-to-crossed source chart. -/
theorem hasFDerivAt_crossedActualSourceChart
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    HasFDerivAt
      (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot)
      (d.crossedActualSourceLinearEquiv hr₀r₁ hr₀a hr₁a
        hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed :
          SixNodeSignedEndpointParameterizedSource gamma beta →L[ℝ]
            SixNodeQuadraticGcdCrossedStateSource) 0 := by
  have hinv := d.hasFDerivAt_crossedCubicStateInverse
    hr₀r₁ hr₀a hr₁a
  have hinv' : HasFDerivAt
      (d.crossedCubicStateInverse hr₀r₁ hr₀a hr₁a)
      ((d.crossedCubicStateLinearEquiv hr₀r₁ hr₀a hr₁a).symm :
        SixNodeQuadraticGcdCubicStateTarget →L[ℝ]
          SixNodeQuadraticGcdCrossedStateSource)
      (sixNodeQuadraticGcdCubicStateMap
        lam base gamma beta pivot 0) := by
    simpa only [sixNodeQuadraticGcdCubicStateMap_zero] using hinv
  have hstate := hasFDerivAt_sixNodeQuadraticGcdCubicStateMap
    hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed
  have hcomp := hinv'.comp
    (f := sixNodeQuadraticGcdCubicStateMap
      lam base gamma beta pivot) 0 hstate
  rw [d.crossedActualSourceLinearEquiv_coe]
  change HasFDerivAt
    (fun p ↦ d.crossedCubicStateInverse hr₀r₁ hr₀a hr₁a
      (sixNodeQuadraticGcdCubicStateMap lam base gamma beta pivot p)) _ 0
  convert hcomp using 1 <;> rfl

/-- The actual-to-crossed source chart is `C⁸` at the collision. -/
theorem crossedActualSourceChart_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    ContDiffAt ℝ 8
      (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot) 0 := by
  have hinv := d.crossedCubicStateInverse_contDiffAt
    hr₀r₁ hr₀a hr₁a
  have hinv' : ContDiffAt ℝ 8
      (d.crossedCubicStateInverse hr₀r₁ hr₀a hr₁a)
      (sixNodeQuadraticGcdCubicStateMap
        lam base gamma beta pivot 0) := by
    simpa only [sixNodeQuadraticGcdCubicStateMap_zero] using hinv
  have hstate := contDiffAt_sixNodeQuadraticGcdCubicStateMap
    (gamma := gamma) (beta := beta) (pivot := pivot) hlam hdet
  exact hinv'.comp
    (f := sixNodeQuadraticGcdCubicStateMap
      lam base gamma beta pivot) 0 (hstate.of_le (by norm_num))

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
