module

public import ProofProject.SixNodeQuadraticGcdAllocationSheets
public import ProofProject.SixNodeQuadraticGcdRawCrossedChart
public import ProofProject.SixNodeSignedEndpointChosenAmplitudeSource

@[expose] public section


/-!
# Signed-source realization of the two quadratic-gcd allocation axes

The same and mixed allocation weights already have endpoint values `x²`
and `y²`.  Keeping the chosen signs gives actual signed endpoint sources.
Their crossed coordinates are exactly the two coordinate axes, and both
actual moving-root normals vanish on them.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 4000000

namespace SixNodeQuadraticGcdSplitRootData

variable {r₀ r₁ a b : ℝ}

/-! ## Transport to the two raw orderings -/

/-- A parameterized signed source, expressed in the lower raw ordering. -/
def lowerRawCurveOfParameterizedSource
    {gamma beta : Fin 6}
    (s : SixNodeSignedEndpointParameterizedSource gamma beta) :
    SixNodeQuadraticGcdRawSource gamma beta :=
  (sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta).symm s

/-- A parameterized signed source, expressed in the upper raw ordering. -/
def upperRawCurveOfParameterizedSource
    {gamma beta : Fin 6}
    (s : SixNodeSignedEndpointParameterizedSource gamma beta) :
    SixNodeQuadraticGcdRawSource gamma beta :=
  (sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta).symm s

@[simp]
theorem lowerRawCurveOfParameterizedSource_apply
    {gamma beta : Fin 6}
    (s : SixNodeSignedEndpointParameterizedSource gamma beta) :
    sixNodeQuadraticGcdLowerRawSourceLinearEquiv gamma beta
        (lowerRawCurveOfParameterizedSource s) = s := by
  exact (sixNodeQuadraticGcdLowerRawSourceLinearEquiv
    gamma beta).apply_symm_apply s

@[simp]
theorem upperRawCurveOfParameterizedSource_apply
    {gamma beta : Fin 6}
    (s : SixNodeSignedEndpointParameterizedSource gamma beta) :
    sixNodeQuadraticGcdUpperRawSourceLinearEquiv gamma beta
        (upperRawCurveOfParameterizedSource s) = s := by
  exact (sixNodeQuadraticGcdUpperRawSourceLinearEquiv
    gamma beta).apply_symm_apply s

@[simp]
theorem lowerRawColonPack_lowerRawCurveOfParameterizedSource
    {gamma beta : Fin 6}
    (s : SixNodeSignedEndpointParameterizedSource gamma beta) :
    sixNodeSignedEndpointLowerRawColonPack
      (lowerRawCurveOfParameterizedSource s) = (s.2, s.1) := by
  rcases s with ⟨⟨x, y⟩, v⟩
  rfl

@[simp]
theorem upperRawColonPack_upperRawCurveOfParameterizedSource
    {gamma beta : Fin 6}
    (s : SixNodeSignedEndpointParameterizedSource gamma beta) :
    sixNodeSignedEndpointUpperRawColonPack
      (upperRawCurveOfParameterizedSource s) = (s.2, s.1) := by
  rcases s with ⟨⟨x, y⟩, v⟩
  rfl

/-- A zero explicit factor normal annihilates both raw moving-root normals
in the lower ordering. -/
theorem lowerRawNormals_zero_of_parameterizedSource
    {lam base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {s : SixNodeSignedEndpointParameterizedSource gamma beta}
    (hweight : sixNodeSignedEndpointParameterizedWeight
      base gamma beta pivot s = w)
    (hnormal : sixNodeExplicitFactorNormal lam w = 0) :
    sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot (lowerRawCurveOfParameterizedSource s) = 0 ∧
      sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot (lowerRawCurveOfParameterizedSource s) = 0 := by
  constructor
  · unfold sixNodeSignedEndpointLowerRawPrimaryNormal
      sixNodeSignedEndpointCurrentLowerMovingNormal
    rw [lowerRawColonPack_lowerRawCurveOfParameterizedSource]
    change (sixNodeExplicitFactorNormal lam
      (sixNodeSignedEndpointParameterizedWeight
        base gamma beta pivot s)).eval _ = 0
    rw [hweight, hnormal]
    simp
  · unfold sixNodeSignedEndpointLowerRawOppositeNormal
      sixNodeSignedEndpointCurrentUpperMovingNormal
    rw [lowerRawColonPack_lowerRawCurveOfParameterizedSource]
    change (sixNodeExplicitFactorNormal lam
      (sixNodeSignedEndpointParameterizedWeight
        base gamma beta pivot s)).eval _ = 0
    rw [hweight, hnormal]
    simp

/-- Upper-order counterpart of
`lowerRawNormals_zero_of_parameterizedSource`. -/
theorem upperRawNormals_zero_of_parameterizedSource
    {lam base w : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {s : SixNodeSignedEndpointParameterizedSource gamma beta}
    (hweight : sixNodeSignedEndpointParameterizedWeight
      base gamma beta pivot s = w)
    (hnormal : sixNodeExplicitFactorNormal lam w = 0) :
    sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot (upperRawCurveOfParameterizedSource s) = 0 ∧
      sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot (upperRawCurveOfParameterizedSource s) = 0 := by
  constructor
  · unfold sixNodeSignedEndpointUpperRawPrimaryNormal
      sixNodeSignedEndpointCurrentUpperMovingNormal
    rw [upperRawColonPack_upperRawCurveOfParameterizedSource]
    change (sixNodeExplicitFactorNormal lam
      (sixNodeSignedEndpointParameterizedWeight
        base gamma beta pivot s)).eval _ = 0
    rw [hweight, hnormal]
    simp
  · unfold sixNodeSignedEndpointUpperRawOppositeNormal
      sixNodeSignedEndpointCurrentLowerMovingNormal
    rw [upperRawColonPack_upperRawCurveOfParameterizedSource]
    change (sixNodeExplicitFactorNormal lam
      (sixNodeSignedEndpointParameterizedWeight
        base gamma beta pivot s)).eval _ = 0
    rw [hweight, hnormal]
    simp

/-- Same-allocation weight represented in the chosen signed source. -/
def sameTwoAmplitudeSignedSource
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
    (p : TwoAmplitudeParameter) :
    SixNodeSignedEndpointParameterizedSource gamma beta :=
  sixNodeSignedEndpointChosenAmplitudeSource
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hsum
      (d.sameTwoAmplitudeWeight lam gamma beta p)
      (d.sameTwoAmplitudeWeight_mass hlam gamma beta p) p.1.1 p.1.2

/-- Mixed-allocation weight represented in the chosen signed source. -/
def mixedTwoAmplitudeSignedSource
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (hsum : ∑ i : Fin 6, base i = 1)
    (p : TwoAmplitudeParameter) :
    SixNodeSignedEndpointParameterizedSource gamma beta :=
  sixNodeSignedEndpointChosenAmplitudeSource
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hsum
      (d.mixedTwoAmplitudeWeight lam gamma beta p)
      (d.mixedTwoAmplitudeWeight_mass hlam gamma beta p) p.1.1 p.1.2

/-- The same allocation is the `v=0` crossed axis. -/
theorem eventually_crossedActualSourceChart_sameTwoAmplitudeSignedSource
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : TwoAmplitudeParameter in nhds 0,
      d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
          (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
            hgb hgp hbp hsum p) =
        ((p.1.1, p.1.2), ((p.2, 0), 0)) := by
  let axis : TwoAmplitudeParameter → SixNodeQuadraticGcdCrossedStateSource :=
    fun p ↦ ((p.1.1, p.1.2), ((p.2, 0), 0))
  have haxis : Tendsto axis (nhds 0) (nhds 0) := by
    have hc : ContinuousAt axis 0 := by
      dsimp only [axis]
      fun_prop
    have haxis_zero : axis 0 = 0 := by rfl
    rw [← haxis_zero]
    exact hc
  have hleft := haxis.eventually
    (d.eventually_crossedCubicStateInverse_crossedCubicStateMap
      hr₀r₁ hr₀a hr₁a)
  have hactual := d.eventually_sameTwoAmplitude_actualZeroNormal
    hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext hfixed hPzero hQzero
  filter_upwards [hleft, hactual] with p hleftp hp
  have hweight :=
    sixNodeSignedEndpointParameterizedWeight_chosenAmplitudeSource
      hbaseGamma hbaseBeta hgb hgp hbp hsum
      (d.sameTwoAmplitudeWeight_mass hlam gamma beta p)
      hp.2.2.2.1 hp.2.2.2.2
  have hstate : sixNodeQuadraticGcdCubicStateMap
      lam base gamma beta pivot
        (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
          hgb hgp hbp hsum p) = d.crossedCubicStateMap (axis p) := by
    apply Prod.ext
    · rfl
    · funext j
      simp only [sixNodeQuadraticGcdCubicStateMap, crossedCubicStateMap,
        axis, sameTwoAmplitudeSignedSource]
      rw [hweight, hp.1]
      change
        (sixNodeQuadraticGcdSameLeft (d.root p.2)).coeff (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ) =
          (d.crossedIncomingCubic ((p.2, 0), 0)).coeff (j : ℕ) -
            (d.crossedIncomingCubic 0).coeff (j : ℕ)
      rw [d.crossedIncomingCubic_same_axis, d.crossedIncomingCubic_zero,
        ← hPzero, d.sameLeft_zero]
  change d.crossedCubicStateInverse hr₀r₁ hr₀a hr₁a
      (sixNodeQuadraticGcdCubicStateMap lam base gamma beta pivot
        (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
          hgb hgp hbp hsum p)) = axis p
  rw [hstate]
  exact hleftp

/-- The mixed allocation is the `u=0` crossed axis. -/
theorem eventually_crossedActualSourceChart_mixedTwoAmplitudeSignedSource
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdMixedLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdMixedRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : TwoAmplitudeParameter in nhds 0,
      d.crossedActualSourceChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
          (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
            hgb hgp hbp hsum p) =
        ((p.1.1, p.1.2), ((0, p.2), 0)) := by
  let axis : TwoAmplitudeParameter → SixNodeQuadraticGcdCrossedStateSource :=
    fun p ↦ ((p.1.1, p.1.2), ((0, p.2), 0))
  have haxis : Tendsto axis (nhds 0) (nhds 0) := by
    have hc : ContinuousAt axis 0 := by
      dsimp only [axis]
      fun_prop
    have haxis_zero : axis 0 = 0 := by rfl
    rw [← haxis_zero]
    exact hc
  have hleft := haxis.eventually
    (d.eventually_crossedCubicStateInverse_crossedCubicStateMap
      hr₀r₁ hr₀a hr₁a)
  have hactual := d.eventually_mixedTwoAmplitude_actualZeroNormal
    hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext hfixed hPzero hQzero
  filter_upwards [hleft, hactual] with p hleftp hp
  have hweight :=
    sixNodeSignedEndpointParameterizedWeight_chosenAmplitudeSource
      hbaseGamma hbaseBeta hgb hgp hbp hsum
      (d.mixedTwoAmplitudeWeight_mass hlam gamma beta p)
      hp.2.2.2.1 hp.2.2.2.2
  have hstate : sixNodeQuadraticGcdCubicStateMap
      lam base gamma beta pivot
        (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
          hgb hgp hbp hsum p) = d.crossedCubicStateMap (axis p) := by
    apply Prod.ext
    · rfl
    · funext j
      simp only [sixNodeQuadraticGcdCubicStateMap, crossedCubicStateMap,
        axis, mixedTwoAmplitudeSignedSource]
      rw [hweight, hp.1]
      change
        (sixNodeQuadraticGcdMixedLeft (d.root p.2)).coeff (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ) =
          (d.crossedIncomingCubic ((0, p.2), 0)).coeff (j : ℕ) -
            (d.crossedIncomingCubic 0).coeff (j : ℕ)
      rw [d.crossedIncomingCubic_mixed_axis, d.crossedIncomingCubic_zero,
        ← hPzero, d.mixedLeft_zero]
  change d.crossedCubicStateInverse hr₀r₁ hr₀a hr₁a
      (sixNodeQuadraticGcdCubicStateMap lam base gamma beta pivot
        (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
          hgb hgp hbp hsum p)) = axis p
  rw [hstate]
  exact hleftp

/-! ## Raw prechart axes and normal vanishing -/

/-- In both raw orderings, the same allocation is the `v = 0` prechart
axis, and both actual moving-root normals vanish on it. -/
theorem eventually_rawCrossedAxesAndNormals_sameTwoAmplitude
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : TwoAmplitudeParameter in nhds 0,
      let s := d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
        hgb hgp hbp hsum p
      d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
          (lowerRawCurveOfParameterizedSource s) =
            ((((p.1.1, p.1.2), p.2), 0), 0) ∧
        sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot
            (lowerRawCurveOfParameterizedSource s) = 0 ∧
        sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot
            (lowerRawCurveOfParameterizedSource s) = 0 ∧
        d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
          (upperRawCurveOfParameterizedSource s) =
            ((((p.1.2, p.1.1), p.2), 0), 0) ∧
        sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot
            (upperRawCurveOfParameterizedSource s) = 0 ∧
        sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot
            (upperRawCurveOfParameterizedSource s) = 0 := by
  have hcross := d.eventually_crossedActualSourceChart_sameTwoAmplitudeSignedSource
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
      hdet henergy hdetNext hfixed hPzero hQzero
  have hactual := d.eventually_sameTwoAmplitude_actualZeroNormal
    hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext hfixed hPzero hQzero
  filter_upwards [hcross, hactual] with p hcrossp hp
  dsimp only
  let s := d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
    hgb hgp hbp hsum p
  have hweight : sixNodeSignedEndpointParameterizedWeight
      base gamma beta pivot s =
        d.sameTwoAmplitudeWeight lam gamma beta p := by
    exact sixNodeSignedEndpointParameterizedWeight_chosenAmplitudeSource
      hbaseGamma hbaseBeta hgb hgp hbp hsum
        (d.sameTwoAmplitudeWeight_mass hlam gamma beta p)
        hp.2.2.2.1 hp.2.2.2.2
  have hlower := lowerRawNormals_zero_of_parameterizedSource
    (lam := lam) hweight hp.2.2.1
  have hupper := upperRawNormals_zero_of_parameterizedSource
    (lam := lam) hweight hp.2.2.1
  refine ⟨?_, hlower.1, hlower.2, ?_, hupper.1, hupper.2⟩
  · unfold lowerRawCrossedPreChart
    rw [lowerRawCurveOfParameterizedSource_apply, hcrossp]
    rfl
  · unfold upperRawCrossedPreChart
    rw [upperRawCurveOfParameterizedSource_apply, hcrossp]
    rfl

/-- In both raw orderings, the mixed allocation is the `u = 0` prechart
axis, and both actual moving-root normals vanish on it. -/
theorem eventually_rawCrossedAxesAndNormals_mixedTwoAmplitude
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdMixedLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdMixedRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : TwoAmplitudeParameter in nhds 0,
      let s := d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
        hgb hgp hbp hsum p
      d.lowerRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
          (lowerRawCurveOfParameterizedSource s) =
            ((((p.1.1, p.1.2), 0), p.2), 0) ∧
        sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot
            (lowerRawCurveOfParameterizedSource s) = 0 ∧
        sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot
            (lowerRawCurveOfParameterizedSource s) = 0 ∧
        d.upperRawCrossedPreChart hr₀r₁ hr₀a hr₁a
          lam base gamma beta pivot
          (upperRawCurveOfParameterizedSource s) =
            ((((p.1.2, p.1.1), 0), p.2), 0) ∧
        sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot
            (upperRawCurveOfParameterizedSource s) = 0 ∧
        sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot
            (upperRawCurveOfParameterizedSource s) = 0 := by
  have hcross := d.eventually_crossedActualSourceChart_mixedTwoAmplitudeSignedSource
    hr₀r₁ hr₀a hr₁a hlam hgb hgp hbp hbaseGamma hbaseBeta hsum
      hdet henergy hdetNext hfixed hPzero hQzero
  have hactual := d.eventually_mixedTwoAmplitude_actualZeroNormal
    hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext hfixed hPzero hQzero
  filter_upwards [hcross, hactual] with p hcrossp hp
  dsimp only
  let s := d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
    hgb hgp hbp hsum p
  have hweight : sixNodeSignedEndpointParameterizedWeight
      base gamma beta pivot s =
        d.mixedTwoAmplitudeWeight lam gamma beta p := by
    exact sixNodeSignedEndpointParameterizedWeight_chosenAmplitudeSource
      hbaseGamma hbaseBeta hgb hgp hbp hsum
        (d.mixedTwoAmplitudeWeight_mass hlam gamma beta p)
        hp.2.2.2.1 hp.2.2.2.2
  have hlower := lowerRawNormals_zero_of_parameterizedSource
    (lam := lam) hweight hp.2.2.1
  have hupper := upperRawNormals_zero_of_parameterizedSource
    (lam := lam) hweight hp.2.2.1
  refine ⟨?_, hlower.1, hlower.2, ?_, hupper.1, hupper.2⟩
  · unfold lowerRawCrossedPreChart
    rw [lowerRawCurveOfParameterizedSource_apply, hcrossp]
    rfl
  · unfold upperRawCrossedPreChart
    rw [upperRawCurveOfParameterizedSource_apply, hcrossp]
    rfl

/-! ## Convergence of the raw allocation curves -/

/-- The same signed allocation, in either raw ordering, converges to the
raw origin. -/
theorem tendsto_rawCurves_sameTwoAmplitude
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    Tendsto
        (fun p : TwoAmplitudeParameter ↦
          lowerRawCurveOfParameterizedSource
            (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum p))
        (nhds 0) (nhds 0) ∧
      Tendsto
        (fun p : TwoAmplitudeParameter ↦
          upperRawCurveOfParameterizedSource
            (d.sameTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum p))
        (nhds 0) (nhds 0) := by
  have hKbase :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed gamma
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed beta
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hwA := d.sameTwoAmplitudeWeight_analyticAt
    hlam hQgamma hQbeta
  have hw0 := d.sameTwoAmplitudeWeight_zero_of_regular
    hlam hgb hdet henergy hfixed hKbase hQzero
  have hw : Tendsto (d.sameTwoAmplitudeWeight lam gamma beta)
      (nhds 0) (nhds base) := by
    have h := hwA.continuousAt.tendsto
    rw [hw0] at h
    exact h
  have hx : Tendsto (fun p : TwoAmplitudeParameter ↦ p.1.1)
      (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (fun p : TwoAmplitudeParameter ↦ p.1.1) 0 :=
      continuousAt_fst.fst
    simpa only [ContinuousAt, Prod.fst_zero] using hc
  have hy : Tendsto (fun p : TwoAmplitudeParameter ↦ p.1.2)
      (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (fun p : TwoAmplitudeParameter ↦ p.1.2) 0 :=
      continuousAt_fst.snd
    simpa only [ContinuousAt, Prod.fst_zero, Prod.snd_zero] using hc
  have hs := tendsto_sixNodeSignedEndpointChosenAmplitudeSource_zero
    hbaseGamma hbaseBeta hgb hgp hbp hsum
      (fun p ↦ d.sameTwoAmplitudeWeight_mass hlam gamma beta p)
      hw hx hy
  constructor
  · exact (sixNodeQuadraticGcdLowerRawSourceLinearEquiv
      gamma beta).symm.continuous.continuousAt.tendsto.comp hs
  · exact (sixNodeQuadraticGcdUpperRawSourceLinearEquiv
      gamma beta).symm.continuous.continuousAt.tendsto.comp hs

/-- Mixed-allocation counterpart of `tendsto_rawCurves_sameTwoAmplitude`. -/
theorem tendsto_rawCurves_mixedTwoAmplitude
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeQuadraticGcdMixedRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    Tendsto
        (fun p : TwoAmplitudeParameter ↦
          lowerRawCurveOfParameterizedSource
            (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum p))
        (nhds 0) (nhds 0) ∧
      Tendsto
        (fun p : TwoAmplitudeParameter ↦
          upperRawCurveOfParameterizedSource
            (d.mixedTwoAmplitudeSignedSource hlam hbaseGamma hbaseBeta
              hgb hgp hbp hsum p))
        (nhds 0) (nhds 0) := by
  have hKbase :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hQgamma :
      (sixNodeQuadraticGcdMixedRight (d.root 0)).eval (lam gamma) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed gamma
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hQbeta :
      (sixNodeQuadraticGcdMixedRight (d.root 0)).eval (lam beta) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed beta
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hwA := d.mixedTwoAmplitudeWeight_analyticAt
    hlam hQgamma hQbeta
  have hw0 := d.mixedTwoAmplitudeWeight_zero_of_regular
    hlam hgb hdet henergy hfixed hKbase hQzero
  have hw : Tendsto (d.mixedTwoAmplitudeWeight lam gamma beta)
      (nhds 0) (nhds base) := by
    have h := hwA.continuousAt.tendsto
    rw [hw0] at h
    exact h
  have hx : Tendsto (fun p : TwoAmplitudeParameter ↦ p.1.1)
      (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (fun p : TwoAmplitudeParameter ↦ p.1.1) 0 :=
      continuousAt_fst.fst
    simpa only [ContinuousAt, Prod.fst_zero] using hc
  have hy : Tendsto (fun p : TwoAmplitudeParameter ↦ p.1.2)
      (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (fun p : TwoAmplitudeParameter ↦ p.1.2) 0 :=
      continuousAt_fst.snd
    simpa only [ContinuousAt, Prod.fst_zero, Prod.snd_zero] using hc
  have hs := tendsto_sixNodeSignedEndpointChosenAmplitudeSource_zero
    hbaseGamma hbaseBeta hgb hgp hbp hsum
      (fun p ↦ d.mixedTwoAmplitudeWeight_mass hlam gamma beta p)
      hw hx hy
  constructor
  · exact (sixNodeQuadraticGcdLowerRawSourceLinearEquiv
      gamma beta).symm.continuous.continuousAt.tendsto.comp hs
  · exact (sixNodeQuadraticGcdUpperRawSourceLinearEquiv
      gamma beta).symm.continuous.continuousAt.tendsto.comp hs

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
