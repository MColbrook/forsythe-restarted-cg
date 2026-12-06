module

public import ProofProject.SixNodeQuadraticGcdCrossedStateChart
public import ProofProject.HorizontalNormalCrossingChartConstructor

@[expose] public section


/-!
# Crossed coordinates in the two raw orderings

The collision-safe crossed state chart orders the variables as
`((gammaAmp,betaAmp),((u,v),z))`. The normal-crossing constructor uses
`((((p,h),u),v),z)`. These elementary equivalences put the lower and
upper raw source orderings into that form while preserving the designated
horizontal amplitude exactly.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 4000000

abbrev SixNodeQuadraticGcdRawSource (gamma beta : Fin 6) :=
  (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ

/-- Lower raw order `((retained,gammaAmp),betaAmp)` to the actual source. -/
noncomputable def sixNodeQuadraticGcdLowerRawSourceLinearEquiv
    (gamma beta : Fin 6) :
    SixNodeQuadraticGcdRawSource gamma beta ≃L[ℝ]
      SixNodeSignedEndpointParameterizedSource gamma beta :=
  ({
    toFun := fun p ↦ ((p.1.2, p.2), p.1.1)
    invFun := fun q ↦ ((q.2, q.1.1), q.1.2)
    left_inv := by intro p; rfl
    right_inv := by intro q; rfl
    map_add' := by intro p q; rfl
    map_smul' := by intro c p; rfl
  } : SixNodeQuadraticGcdRawSource gamma beta ≃ₗ[ℝ]
      SixNodeSignedEndpointParameterizedSource gamma beta).toContinuousLinearEquiv

/-- Upper raw order `((retained,betaAmp),gammaAmp)` to the actual source. -/
noncomputable def sixNodeQuadraticGcdUpperRawSourceLinearEquiv
    (gamma beta : Fin 6) :
    SixNodeQuadraticGcdRawSource gamma beta ≃L[ℝ]
      SixNodeSignedEndpointParameterizedSource gamma beta :=
  ({
    toFun := fun p ↦ ((p.2, p.1.2), p.1.1)
    invFun := fun q ↦ ((q.2, q.1.2), q.1.1)
    left_inv := by intro p; rfl
    right_inv := by intro q; rfl
    map_add' := by intro p q; rfl
    map_smul' := by intro c p; rfl
  } : SixNodeQuadraticGcdRawSource gamma beta ≃ₗ[ℝ]
      SixNodeSignedEndpointParameterizedSource gamma beta).toContinuousLinearEquiv

/-- Reorder crossed state variables for the lower chart.  The passive
coordinate is the lower amplitude and the horizontal coordinate is the
upper amplitude. -/
noncomputable def sixNodeQuadraticGcdLowerCrossedCoordLinearEquiv :
    SixNodeQuadraticGcdCrossedStateSource ≃L[ℝ]
      HorizontalNormalCrossingCoord ℝ :=
  ({
    toFun := fun p ↦
      ((((p.1.1, p.1.2), p.2.1.1), p.2.1.2), p.2.2)
    invFun := fun q ↦
      ((q.1.1.1.1, q.1.1.1.2), ((q.1.1.2, q.1.2), q.2))
    left_inv := by intro p; rfl
    right_inv := by intro q; rfl
    map_add' := by intro p q; rfl
    map_smul' := by intro c p; rfl
  } : SixNodeQuadraticGcdCrossedStateSource ≃ₗ[ℝ]
      HorizontalNormalCrossingCoord ℝ).toContinuousLinearEquiv

/-- Reflected reorder for the upper chart. -/
noncomputable def sixNodeQuadraticGcdUpperCrossedCoordLinearEquiv :
    SixNodeQuadraticGcdCrossedStateSource ≃L[ℝ]
      HorizontalNormalCrossingCoord ℝ :=
  ({
    toFun := fun p ↦
      ((((p.1.2, p.1.1), p.2.1.1), p.2.1.2), p.2.2)
    invFun := fun q ↦
      ((q.1.1.1.2, q.1.1.1.1), ((q.1.1.2, q.1.2), q.2))
    left_inv := by intro p; rfl
    right_inv := by intro q; rfl
    map_add' := by intro p q; rfl
    map_smul' := by intro c p; rfl
  } : SixNodeQuadraticGcdCrossedStateSource ≃ₗ[ℝ]
      HorizontalNormalCrossingCoord ℝ).toContinuousLinearEquiv

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- Preliminary lower raw chart, before replacing the final simple-root
coordinate by the actual lower primary normal. -/
def lowerRawCrossedPreChart
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    SixNodeQuadraticGcdRawSource gamma beta →
      HorizontalNormalCrossingCoord ℝ :=
  fun p ↦ sixNodeQuadraticGcdLowerCrossedCoordLinearEquiv
    (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot
        (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta p))

/-- Preliminary upper raw chart. -/
def upperRawCrossedPreChart
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    SixNodeQuadraticGcdRawSource gamma beta →
      HorizontalNormalCrossingCoord ℝ :=
  fun p ↦ sixNodeQuadraticGcdUpperCrossedCoordLinearEquiv
    (d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot
        (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta p))

@[simp]
theorem lowerRawCrossedPreChart_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot 0 = 0 := by
  simp [lowerRawCrossedPreChart]

@[simp]
theorem upperRawCrossedPreChart_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
      lam base gamma beta pivot 0 = 0 := by
  simp [upperRawCrossedPreChart]

/-- Invertible first jet of the preliminary lower raw chart. -/
noncomputable def lowerRawCrossedPreLinearEquiv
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
    SixNodeQuadraticGcdRawSource gamma beta ≃L[ℝ]
      HorizontalNormalCrossingCoord ℝ :=
  (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta).trans
    ((d.crossedActualSourceLinearEquiv hr₀r₁ hr₀a hr₁a
      hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed).trans
        sixNodeQuadraticGcdLowerCrossedCoordLinearEquiv)

/-- Invertible first jet of the preliminary upper raw chart. -/
noncomputable def upperRawCrossedPreLinearEquiv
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
    SixNodeQuadraticGcdRawSource gamma beta ≃L[ℝ]
      HorizontalNormalCrossingCoord ℝ :=
  (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta).trans
    ((d.crossedActualSourceLinearEquiv hr₀r₁ hr₀a hr₁a
      hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed).trans
        sixNodeQuadraticGcdUpperCrossedCoordLinearEquiv)

theorem hasFDerivAt_lowerRawCrossedPreChart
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
      (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot)
      (d.lowerRawCrossedPreLinearEquiv hr₀r₁ hr₀a hr₁a
        hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed :
          SixNodeQuadraticGcdRawSource gamma beta →L[ℝ]
            HorizontalNormalCrossingCoord ℝ) 0 := by
  have hraw : HasFDerivAt
      (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
        sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta p)
      (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta :
        SixNodeQuadraticGcdRawSource gamma beta →L[ℝ]
          SixNodeSignedEndpointParameterizedSource gamma beta) 0 :=
    (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta).hasFDerivAt
  have hcross := d.hasFDerivAt_crossedActualSourceChart
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp hbaseGamma hbaseBeta
      hdet henergy hsum hfixed
  have hmiddle := hcross.comp
    (f := fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
      sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta p) 0 hraw
  have hout := sixNodeQuadraticGcdLowerCrossedCoordLinearEquiv.hasFDerivAt.comp
    (f := fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
      d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot
          (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta p))
    0 hmiddle
  convert hout using 1 <;> rfl

theorem hasFDerivAt_upperRawCrossedPreChart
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
      (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot)
      (d.upperRawCrossedPreLinearEquiv hr₀r₁ hr₀a hr₁a
        hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed :
          SixNodeQuadraticGcdRawSource gamma beta →L[ℝ]
            HorizontalNormalCrossingCoord ℝ) 0 := by
  have hraw : HasFDerivAt
      (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
        sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta p)
      (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta :
        SixNodeQuadraticGcdRawSource gamma beta →L[ℝ]
          SixNodeSignedEndpointParameterizedSource gamma beta) 0 :=
    (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta).hasFDerivAt
  have hcross := d.hasFDerivAt_crossedActualSourceChart
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp hbaseGamma hbaseBeta
      hdet henergy hsum hfixed
  have hmiddle := hcross.comp
    (f := fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
      sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta p) 0 hraw
  have hout := sixNodeQuadraticGcdUpperCrossedCoordLinearEquiv.hasFDerivAt.comp
    (f := fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
      d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot
          (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta p))
    0 hmiddle
  convert hout using 1 <;> rfl

theorem lowerRawCrossedPreChart_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    ContDiffAt ℝ 8
      (d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot) 0 := by
  have hraw : ContDiffAt ℝ 8
      (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
        sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta p) 0 :=
    (sixNodeQuadraticGcdLowerRawSourceLinearEquiv
      gamma beta).contDiff.contDiffAt
  have hmiddle :=
    (d.crossedActualSourceChart_contDiffAt hr₀r₁ hr₀a hr₁a
      (gamma := gamma) (beta := beta) (pivot := pivot) hlam hdet).comp
      (f := fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
        sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta p) 0 hraw
  exact sixNodeQuadraticGcdLowerCrossedCoordLinearEquiv.contDiff.contDiffAt.comp
    (f := fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
      d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot
          (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta p))
    0 hmiddle

theorem upperRawCrossedPreChart_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    ContDiffAt ℝ 8
      (d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot) 0 := by
  have hraw : ContDiffAt ℝ 8
      (fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
        sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta p) 0 :=
    (sixNodeQuadraticGcdUpperRawSourceLinearEquiv
      gamma beta).contDiff.contDiffAt
  have hmiddle :=
    (d.crossedActualSourceChart_contDiffAt hr₀r₁ hr₀a hr₁a
      (gamma := gamma) (beta := beta) (pivot := pivot) hlam hdet).comp
      (f := fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
        sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta p) 0 hraw
  exact sixNodeQuadraticGcdUpperCrossedCoordLinearEquiv.contDiff.contDiffAt.comp
    (f := fun p : SixNodeQuadraticGcdRawSource gamma beta ↦
      d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
        lam base gamma beta pivot
          (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta p))
    0 hmiddle

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
