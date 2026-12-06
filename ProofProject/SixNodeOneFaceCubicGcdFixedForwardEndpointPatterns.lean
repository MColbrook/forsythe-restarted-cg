module

public import ProofProject.SixNodeOneFaceCubicGcdFixedForwardConditional

@[expose] public section


/-!
# Endpoint patterns for the one-face cubic-gcd chart

At a one-face endpoint only the returned normal facing the deleted recovered
root has the squared-amplitude barrier. The reflected returned normal has an
ordinary positive transverse coefficient. This module gives the two
orientation-dependent patterns and supplies the common four-line transfer.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 7000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}
variable {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
variable {hlam : Function.Injective lam} {hap : alpha ≠ pivot}
variable {hbaseAlpha : base alpha = 0}
variable {hsum : ∑ i : Fin 6, base i = 1}
variable {hdet : (finiteMomentGram 3 lam base).det ≠ 0}
variable {henergy : threeStepWeightEnergy lam base ≠ 0}
variable {hfixed : sixNodeCanonicalCubic lam base *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
    sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
variable {d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂}

/-- The common analytic input to the one-face barrier, allowing independent
nonnegative endpoint factors for the two returned normals. -/
structure OneFaceFourLinePositiveEndpointPatternData
    (change : OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (square : OneFaceFourLineReturnedNormalPairSquareData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) where
  lowerEndpoint : SixNodeCubicGcdFourLineSource → ℝ
  upperEndpoint : SixNodeCubicGcdFourLineSource → ℝ
  lowerUnit : SixNodeCubicGcdFourLineSource → ℝ
  upperUnit : SixNodeCubicGcdFourLineSource → ℝ
  lowerEndpoint_nonneg : ∀ᶠ x in nhds 0, 0 ≤ lowerEndpoint x
  upperEndpoint_nonneg : ∀ᶠ x in nhds 0, 0 ≤ upperEndpoint x
  lowerUnit_continuousAt : ContinuousAt lowerUnit 0
  upperUnit_continuousAt : ContinuousAt upperUnit 0
  lowerUnit_pos : 0 < lowerUnit 0
  upperUnit_pos : 0 < upperUnit 0
  lower_factor : ∀ᶠ x in nhds 0,
    change.lowerOppositeCoefficient square x =
      lowerEndpoint x * lowerUnit x
  upper_factor : ∀ᶠ x in nhds 0,
    change.upperOppositeCoefficient square x =
      upperEndpoint x * upperUnit x

namespace OneFaceFourLineCurrentNormalGeneratorChangeData

/-- Upper-deleted endpoint law: the lower returned-normal coefficient has
the squared missing-amplitude factor, while the upper coefficient is an
ordinary positive unit. -/
def HasPositiveUpperDeletedEndpointCoefficients
    (change : OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (square : OneFaceFourLineReturnedNormalPairSquareData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) :
    Prop :=
  ∃ lowerUnit upperUnit : SixNodeCubicGcdFourLineSource → ℝ,
    ContinuousAt lowerUnit 0 ∧ ContinuousAt upperUnit 0 ∧
    0 < lowerUnit 0 ∧ 0 < upperUnit 0 ∧
    (∀ᶠ x in nhds 0,
      change.lowerOppositeCoefficient square x =
        (d.oneFaceFourLineChart
          hlam hap hbaseAlpha hsum hdet henergy hfixed x).2 ^ 2 *
            lowerUnit x) ∧
    (∀ᶠ x in nhds 0,
      change.upperOppositeCoefficient square x = upperUnit x)

/-- Lower-deleted endpoint law, reflected from the upper-deleted one. -/
def HasPositiveLowerDeletedEndpointCoefficients
    (change : OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (square : OneFaceFourLineReturnedNormalPairSquareData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) :
    Prop :=
  ∃ lowerUnit upperUnit : SixNodeCubicGcdFourLineSource → ℝ,
    ContinuousAt lowerUnit 0 ∧ ContinuousAt upperUnit 0 ∧
    0 < lowerUnit 0 ∧ 0 < upperUnit 0 ∧
    (∀ᶠ x in nhds 0,
      change.lowerOppositeCoefficient square x = lowerUnit x) ∧
    (∀ᶠ x in nhds 0,
      change.upperOppositeCoefficient square x =
        (d.oneFaceFourLineChart
          hlam hap hbaseAlpha hsum hdet henergy hfixed x).2 ^ 2 *
            upperUnit x)

theorem lowerOppositeCoefficient_continuousAt
    (change : OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (square : OneFaceFourLineReturnedNormalPairSquareData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) :
    ContinuousAt (change.lowerOppositeCoefficient square) 0 := by
  exact (((change.primaryUpper_continuousAt.pow 2).mul
    square.lowerQuad_continuousAt).add
      ((change.primaryUpper_continuousAt.mul
        change.oppositeUpper_continuousAt).mul
          square.lowerCross_continuousAt)).add
    ((change.oppositeUpper_continuousAt.pow 2).mul
      square.lowerOpposite_continuousAt)

theorem upperOppositeCoefficient_continuousAt
    (change : OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (square : OneFaceFourLineReturnedNormalPairSquareData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) :
    ContinuousAt (change.upperOppositeCoefficient square) 0 := by
  exact (((change.primaryLower_continuousAt.pow 2).mul
    square.upperQuad_continuousAt).add
      ((change.primaryLower_continuousAt.mul
        change.oppositeLower_continuousAt).mul
          square.upperCross_continuousAt)).add
    ((change.oppositeLower_continuousAt.pow 2).mul
      square.upperOpposite_continuousAt)

/-- To close the upper-deleted endpoint pattern it is enough to factor the
single degenerate coefficient and prove positivity of the ordinary
transverse coefficient at the base point. -/
theorem hasPositiveUpperDeletedEndpointCoefficients_of_lowerFactor
    (change : OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (square : OneFaceFourLineReturnedNormalPairSquareData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (lowerUnit : SixNodeCubicGcdFourLineSource → ℝ)
    (hlowerUnit : ContinuousAt lowerUnit 0)
    (hlowerUnitPos : 0 < lowerUnit 0)
    (hlowerFactor : ∀ᶠ x in nhds 0,
      change.lowerOppositeCoefficient square x =
        (d.oneFaceFourLineChart
          hlam hap hbaseAlpha hsum hdet henergy hfixed x).2 ^ 2 *
            lowerUnit x)
    (hupperPos : 0 < change.upperOppositeCoefficient square 0) :
    change.HasPositiveUpperDeletedEndpointCoefficients square := by
  refine ⟨lowerUnit, change.upperOppositeCoefficient square,
    hlowerUnit, change.upperOppositeCoefficient_continuousAt square,
    hlowerUnitPos, hupperPos, hlowerFactor, ?_⟩
  exact Filter.Eventually.of_forall fun _ ↦ rfl

/-- Reflected minimal closure input for a lower-deleted endpoint. -/
theorem hasPositiveLowerDeletedEndpointCoefficients_of_upperFactor
    (change : OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (square : OneFaceFourLineReturnedNormalPairSquareData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (upperUnit : SixNodeCubicGcdFourLineSource → ℝ)
    (hupperUnit : ContinuousAt upperUnit 0)
    (hupperUnitPos : 0 < upperUnit 0)
    (hupperFactor : ∀ᶠ x in nhds 0,
      change.upperOppositeCoefficient square x =
        (d.oneFaceFourLineChart
          hlam hap hbaseAlpha hsum hdet henergy hfixed x).2 ^ 2 *
            upperUnit x)
    (hlowerPos : 0 < change.lowerOppositeCoefficient square 0) :
    change.HasPositiveLowerDeletedEndpointCoefficients square := by
  refine ⟨change.lowerOppositeCoefficient square, upperUnit,
    change.lowerOppositeCoefficient_continuousAt square, hupperUnit,
    hlowerPos, hupperUnitPos, ?_, hupperFactor⟩
  exact Filter.Eventually.of_forall fun _ ↦ rfl

theorem nonempty_positiveEndpointPattern_of_upperDeleted
    (change : OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (square : OneFaceFourLineReturnedNormalPairSquareData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (h : change.HasPositiveUpperDeletedEndpointCoefficients square) :
    Nonempty (OneFaceFourLinePositiveEndpointPatternData change square) := by
  obtain ⟨lowerUnit, upperUnit, hlower, hupper,
    hlowerPos, hupperPos, hlowerFactor, hupperFactor⟩ := h
  exact ⟨{
    lowerEndpoint := fun x ↦
      (d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed x).2 ^ 2
    upperEndpoint := fun _ ↦ 1
    lowerUnit := lowerUnit
    upperUnit := upperUnit
    lowerEndpoint_nonneg := Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
    upperEndpoint_nonneg := Filter.Eventually.of_forall fun _ ↦ zero_le_one
    lowerUnit_continuousAt := hlower
    upperUnit_continuousAt := hupper
    lowerUnit_pos := hlowerPos
    upperUnit_pos := hupperPos
    lower_factor := hlowerFactor
    upper_factor := by
      filter_upwards [hupperFactor] with x hx
      simpa using hx }⟩

theorem nonempty_positiveEndpointPattern_of_lowerDeleted
    (change : OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (square : OneFaceFourLineReturnedNormalPairSquareData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (h : change.HasPositiveLowerDeletedEndpointCoefficients square) :
    Nonempty (OneFaceFourLinePositiveEndpointPatternData change square) := by
  obtain ⟨lowerUnit, upperUnit, hlower, hupper,
    hlowerPos, hupperPos, hlowerFactor, hupperFactor⟩ := h
  exact ⟨{
    lowerEndpoint := fun _ ↦ 1
    upperEndpoint := fun x ↦
      (d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed x).2 ^ 2
    lowerUnit := lowerUnit
    upperUnit := upperUnit
    lowerEndpoint_nonneg := Filter.Eventually.of_forall fun _ ↦ zero_le_one
    upperEndpoint_nonneg := Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
    lowerUnit_continuousAt := hlower
    upperUnit_continuousAt := hupper
    lowerUnit_pos := hlowerPos
    upperUnit_pos := hupperPos
    lower_factor := by
      filter_upwards [hlowerFactor] with x hx
      simpa using hx
    upper_factor := hupperFactor }⟩

end OneFaceFourLineCurrentNormalGeneratorChangeData

/-- The passive second coordinate of the four-line source is the
signed missing amplitude read by the one-face chart. -/
theorem eventually_oneFaceFourLineChart_snd_eq_sourceAmplitude
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    ∀ᶠ x : SixNodeCubicGcdFourLineSource in nhds 0,
      (d.oneFaceFourLineChart
        hlam hap hbaseAlpha hsum hdet henergy hfixed x).2 = x.1.1.1 1 := by
  have hread := d.eventually_oneFacePKSignedCoordinateMap_oneFaceRootKChart
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  have ht : Tendsto sixNodeOneFaceCubicGcdFourLineToRootK
      (nhds (0 : SixNodeCubicGcdFourLineSource))
      (nhds (0 : SixNodeOneFaceCubicGcdRootKSource)) := by
    have hc : ContinuousAt sixNodeOneFaceCubicGcdFourLineToRootK
        (0 : SixNodeCubicGcdFourLineSource) :=
      (contDiff_sixNodeOneFaceCubicGcdFourLineToRootK 1).continuous.continuousAt
    simpa only [sixNodeOneFaceCubicGcdFourLineToRootK_zero] using hc.tendsto
  have hpull := ht.eventually hread
  filter_upwards [hpull] with x hx
  have hsnd := congrArg Prod.snd hx
  simpa only [oneFaceFourLineChart, sixNodeOneFacePKSignedCoordinateMap,
    oneFaceRootKStateMap, sixNodeOneFaceCubicGcdFourLineToRootK] using hsnd

namespace OneFaceFourLineCurrentNormalGeneratorChangeData

/-- A factorization in the passive source coordinate is equivalent
to the chart-amplitude factorization required downstream. -/
theorem hasPositiveUpperDeletedEndpointCoefficients_of_sourceAmplitudeFactor
    (change : OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (square : OneFaceFourLineReturnedNormalPairSquareData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (lowerUnit : SixNodeCubicGcdFourLineSource → ℝ)
    (hlowerUnit : ContinuousAt lowerUnit 0)
    (hlowerUnitPos : 0 < lowerUnit 0)
    (hlowerFactor : ∀ᶠ x in nhds 0,
      change.lowerOppositeCoefficient square x =
        (x.1.1.1 1) ^ 2 * lowerUnit x)
    (hupperPos : 0 < change.upperOppositeCoefficient square 0) :
    change.HasPositiveUpperDeletedEndpointCoefficients square := by
  have hamp := d.eventually_oneFaceFourLineChart_snd_eq_sourceAmplitude
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  apply change.hasPositiveUpperDeletedEndpointCoefficients_of_lowerFactor
    square lowerUnit hlowerUnit hlowerUnitPos
  · filter_upwards [hlowerFactor, hamp] with x hx hampx
    rw [hx, hampx]
  · exact hupperPos

/-- Reflected source-amplitude factorization adapter. -/
theorem hasPositiveLowerDeletedEndpointCoefficients_of_sourceAmplitudeFactor
    (change : OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (square : OneFaceFourLineReturnedNormalPairSquareData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (upperUnit : SixNodeCubicGcdFourLineSource → ℝ)
    (hupperUnit : ContinuousAt upperUnit 0)
    (hupperUnitPos : 0 < upperUnit 0)
    (hupperFactor : ∀ᶠ x in nhds 0,
      change.upperOppositeCoefficient square x =
        (x.1.1.1 1) ^ 2 * upperUnit x)
    (hlowerPos : 0 < change.lowerOppositeCoefficient square 0) :
    change.HasPositiveLowerDeletedEndpointCoefficients square := by
  have hamp := d.eventually_oneFaceFourLineChart_snd_eq_sourceAmplitude
    hlam hap hbaseAlpha hsum hdet henergy hfixed
  apply change.hasPositiveLowerDeletedEndpointCoefficients_of_upperFactor
    square upperUnit hupperUnit hupperUnitPos
  · filter_upwards [hupperFactor, hamp] with x hx hampx
    rw [hx, hampx]
  · exact hlowerPos

end OneFaceFourLineCurrentNormalGeneratorChangeData

end SixNodeCubicGcdSplitRootData

/-! ## transfer with independent endpoint factors -/

namespace SixNodeClusterSubsequenceFixedForwardData

theorem nonempty_of_oneFaceSelfDualCubicGcd_of_fourLineEndpointPattern
    {lam base : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rhoSeq sigmaSeq rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rhoSeq sigmaSeq rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    {alpha pivot : Fin 6}
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {r₀ r₁ r₂ : ℝ}
    (split : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (square : split.OneFaceFourLineReturnedNormalPairSquareData
      lam base alpha pivot hord.injective hap hbaseAlpha hbaseSum
        hdet henergy hfixed)
    (change : split.OneFaceFourLineCurrentNormalGeneratorChangeData
      lam base alpha pivot hord.injective hap hbaseAlpha hbaseSum
        hdet henergy hfixed)
    (pattern :
      SixNodeCubicGcdSplitRootData.OneFaceFourLinePositiveEndpointPatternData
        change square)
    {m : ℝ} (hm : m < 1) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m) := by
  let lowerEndpoint := pattern.lowerEndpoint
  let upperEndpoint := pattern.upperEndpoint
  let lowerUnit := pattern.lowerUnit
  let upperUnit := pattern.upperUnit
  have hlowerEndpoint := pattern.lowerEndpoint_nonneg
  have hupperEndpoint := pattern.upperEndpoint_nonneg
  have hlowerUnit := pattern.lowerUnit_continuousAt
  have hupperUnit := pattern.upperUnit_continuousAt
  have hlowerUnitPos := pattern.lowerUnit_pos
  have hupperUnitPos := pattern.upperUnit_pos
  have hlowerFactor := pattern.lower_factor
  have hupperFactor := pattern.upper_factor
  let phi : SixNodeCubicGcdFourLineSource →
      SixNodeOneFaceWeightChartSpace alpha :=
    split.oneFaceFourLineChart hord.injective hap hbaseAlpha hbaseSum
      hdet henergy hfixed
  let lowerCurrent : SixNodeCubicGcdFourLineSource → ℝ :=
    split.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
      hord.injective hap hbaseAlpha hbaseSum hdet henergy hfixed
  let upperCurrent : SixNodeCubicGcdFourLineSource → ℝ :=
    split.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
      hord.injective hap hbaseAlpha hbaseSum hdet henergy hfixed
  let lowerReturned : SixNodeCubicGcdFourLineSource → ℝ :=
    split.oneFaceFourLineReturnedLowerNormal lam base alpha pivot
      hord.injective hap hbaseAlpha hbaseSum hdet henergy hfixed
  let upperReturned : SixNodeCubicGcdFourLineSource → ℝ :=
    split.oneFaceFourLineReturnedUpperNormal lam base alpha pivot
      hord.injective hap hbaseAlpha hbaseSum hdet henergy hfixed
  let lowerA : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    change.primaryLower x ^ 2 * square.lowerQuad x +
      change.primaryLower x * change.oppositeLower x * square.lowerCross x +
      change.oppositeLower x ^ 2 * square.lowerOpposite x
  let lowerMixed : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    2 * change.primaryLower x * change.primaryUpper x * square.lowerQuad x +
      (change.primaryLower x * change.oppositeUpper x +
          change.primaryUpper x * change.oppositeLower x) *
        square.lowerCross x +
      2 * change.oppositeLower x * change.oppositeUpper x *
        square.lowerOpposite x
  let upperA : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    change.primaryUpper x ^ 2 * square.upperQuad x +
      change.primaryUpper x * change.oppositeUpper x * square.upperCross x +
      change.oppositeUpper x ^ 2 * square.upperOpposite x
  let upperMixed : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    2 * change.primaryUpper x * change.primaryLower x * square.upperQuad x +
      (change.primaryUpper x * change.oppositeLower x +
          change.primaryLower x * change.oppositeUpper x) *
        square.upperCross x +
      2 * change.oppositeUpper x * change.oppositeLower x *
        square.upperOpposite x
  have hlowerA : ContinuousAt lowerA 0 := by
    dsimp only [lowerA]
    exact (((change.primaryLower_continuousAt.pow 2).mul
      square.lowerQuad_continuousAt).add
        ((change.primaryLower_continuousAt.mul
          change.oppositeLower_continuousAt).mul
            square.lowerCross_continuousAt)).add
      ((change.oppositeLower_continuousAt.pow 2).mul
        square.lowerOpposite_continuousAt)
  have hlowerMixed : ContinuousAt lowerMixed 0 := by
    dsimp only [lowerMixed]
    exact ((((continuousAt_const.mul
      change.primaryLower_continuousAt).mul
        change.primaryUpper_continuousAt).mul
          square.lowerQuad_continuousAt).add
      (((change.primaryLower_continuousAt.mul
          change.oppositeUpper_continuousAt).add
        (change.primaryUpper_continuousAt.mul
          change.oppositeLower_continuousAt)).mul
            square.lowerCross_continuousAt)).add
      (((continuousAt_const.mul
        change.oppositeLower_continuousAt).mul
          change.oppositeUpper_continuousAt).mul
            square.lowerOpposite_continuousAt)
  have hupperA : ContinuousAt upperA 0 := by
    dsimp only [upperA]
    exact (((change.primaryUpper_continuousAt.pow 2).mul
      square.upperQuad_continuousAt).add
        ((change.primaryUpper_continuousAt.mul
          change.oppositeUpper_continuousAt).mul
            square.upperCross_continuousAt)).add
      ((change.oppositeUpper_continuousAt.pow 2).mul
        square.upperOpposite_continuousAt)
  have hupperMixed : ContinuousAt upperMixed 0 := by
    dsimp only [upperMixed]
    exact ((((continuousAt_const.mul
      change.primaryUpper_continuousAt).mul
        change.primaryLower_continuousAt).mul
          square.upperQuad_continuousAt).add
      (((change.primaryUpper_continuousAt.mul
          change.oppositeLower_continuousAt).add
        (change.primaryLower_continuousAt.mul
          change.oppositeUpper_continuousAt)).mul
            square.upperCross_continuousAt)).add
      (((continuousAt_const.mul
        change.oppositeUpper_continuousAt).mul
          change.oppositeLower_continuousAt).mul
            square.upperOpposite_continuousAt)
  have hlowerIntrinsic : ∀ᶠ x in nhds 0,
      split.oneFaceFourLineLowerIncrement lam base alpha pivot
          hord.injective hap hbaseAlpha hbaseSum hdet henergy hfixed x =
        lowerCurrent x ^ 2 * lowerA x +
          lowerCurrent x * upperCurrent x * lowerMixed x +
          lowerEndpoint x * upperCurrent x ^ 2 * lowerUnit x := by
    filter_upwards [square.lower_square, change.primary_eq,
      change.opposite_eq, hlowerFactor] with x hx hp ho hfactor
    rw [hp, ho] at hx
    rw [hx]
    change change.lowerOppositeCoefficient square x =
      lowerEndpoint x * lowerUnit x at hfactor
    have hfactor' : lowerEndpoint x * upperCurrent x ^ 2 * lowerUnit x =
        upperCurrent x ^ 2 *
          change.lowerOppositeCoefficient square x := by
      rw [hfactor]
      ring
    rw [hfactor']
    dsimp only [lowerCurrent, upperCurrent, lowerA, lowerMixed,
      SixNodeCubicGcdSplitRootData.OneFaceFourLineCurrentNormalGeneratorChangeData.lowerOppositeCoefficient]
    ring
  have hupperIntrinsic : ∀ᶠ x in nhds 0,
      split.oneFaceFourLineUpperIncrement lam base alpha pivot
          hord.injective hap hbaseAlpha hbaseSum hdet henergy hfixed x =
        upperCurrent x ^ 2 * upperA x +
          upperCurrent x * lowerCurrent x * upperMixed x +
          upperEndpoint x * lowerCurrent x ^ 2 * upperUnit x := by
    filter_upwards [square.upper_square, change.primary_eq,
      change.opposite_eq, hupperFactor] with x hx hp ho hfactor
    rw [hp, ho] at hx
    rw [hx]
    change change.upperOppositeCoefficient square x =
      upperEndpoint x * upperUnit x at hfactor
    have hfactor' : upperEndpoint x * lowerCurrent x ^ 2 * upperUnit x =
        lowerCurrent x ^ 2 *
          change.upperOppositeCoefficient square x := by
      rw [hfactor]
      ring
    rw [hfactor']
    dsimp only [lowerCurrent, upperCurrent, upperA, upperMixed,
      SixNodeCubicGcdSplitRootData.OneFaceFourLineCurrentNormalGeneratorChangeData.upperOppositeCoefficient]
    ring
  have hphi : ContDiffAt ℝ 1 phi 0 := by
    exact (split.oneFaceFourLineChart_contDiffAt_twelve
      hord.injective hap hbaseAlpha hbaseSum hdet henergy hfixed).of_le
        (by norm_num)
  have hphi0 : phi 0 = 0 := by
    calc
      phi 0 = sixNodeOneFaceWeightChartOrigin alpha := by
        simpa only [phi] using
          (split.oneFaceFourLineChart_zero
            hord.injective hap hbaseAlpha hbaseSum hdet henergy hfixed)
      _ = 0 := by
        apply Prod.ext
        · rfl
        · rfl
  obtain ⟨hlowerChartA, hupperChartA⟩ :=
    analyticAt_sixNodeOneFaceCurrentMovingNormals
      (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
        hdetNext henergyNext hK hrs
  have hlowerCurrent : ContinuousAt lowerCurrent 0 := by
    have houter : ContDiffAt ℝ 1
        (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot)
          (phi 0) := by
      rw [hphi0]
      exact hlowerChartA.contDiffAt.of_le
        (show (1 : WithTop ℕ∞) ≤ ⊤ by simp)
    have hcomp := houter.comp 0 hphi
    change ContinuousAt
      (sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot ∘ phi) 0
    exact hcomp.continuousAt
  have hupperCurrent : ContinuousAt upperCurrent 0 := by
    have houter : ContDiffAt ℝ 1
        (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot)
          (phi 0) := by
      rw [hphi0]
      exact hupperChartA.contDiffAt.of_le
        (show (1 : WithTop ℕ∞) ≤ ⊤ by simp)
    have hcomp := houter.comp 0 hphi
    change ContinuousAt
      (sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot ∘ phi) 0
    exact hcomp.continuousAt
  have hnormal0 := sixNodeOneFace_movingNormals_origin_eq_zero
    (alpha := alpha) (pivot := pivot) hord.injective hdet henergy
      hdetNext henergyNext hfixed hK hrs
  have hlowerCurrent0 : lowerCurrent 0 = 0 := by
    change sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
      (phi 0) = 0
    rw [hphi0]
    exact hnormal0.1
  have hupperCurrent0 : upperCurrent 0 = 0 := by
    change sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
      (phi 0) = 0
    rw [hphi0]
    exact hnormal0.2.1
  have hlowerJet : ∀ᶠ x in nhds 0,
      lowerReturned x = lowerCurrent x * (1 : ℝ) +
        lowerCurrent x ^ 2 * lowerA x +
        lowerCurrent x * upperCurrent x * lowerMixed x +
        lowerEndpoint x * upperCurrent x ^ 2 * lowerUnit x := by
    filter_upwards [hlowerIntrinsic] with x hx
    change lowerReturned x - lowerCurrent x = _ at hx
    linarith
  have hupperJet : ∀ᶠ x in nhds 0,
      upperReturned x = upperCurrent x * (1 : ℝ) +
        upperCurrent x ^ 2 * upperA x +
        upperCurrent x * lowerCurrent x * upperMixed x +
        upperEndpoint x * lowerCurrent x ^ 2 * upperUnit x := by
    filter_upwards [hupperIntrinsic] with x hx
    change upperReturned x - upperCurrent x = _ at hx
    linarith
  have hlowerFourRaw :=
    eventually_fixedMultiplier_forward_of_oneFaceIntrinsicSquareJet
      hlowerCurrent hlowerCurrent0 hupperCurrent hupperCurrent0
        continuousAt_const rfl hlowerA hlowerMixed hlowerUnit
          hlowerUnitPos hm hlowerJet
  have hupperFourRaw :=
    eventually_fixedMultiplier_forward_of_oneFaceIntrinsicSquareJet
      hupperCurrent hupperCurrent0 hlowerCurrent hlowerCurrent0
        continuousAt_const rfl hupperA hupperMixed hupperUnit
          hupperUnitPos hm hupperJet
  have hlowerFour : ∀ᶠ x in nhds 0,
      0 ≤ lowerCurrent x → m * lowerCurrent x ≤ lowerReturned x := by
    filter_upwards [hlowerFourRaw, hlowerEndpoint] with x hx hendpoint
    exact fun hz ↦ hx hendpoint hz
  have hupperFour : ∀ᶠ x in nhds 0,
      0 ≤ upperCurrent x → m * upperCurrent x ≤ upperReturned x := by
    filter_upwards [hupperFourRaw, hupperEndpoint] with x hx hendpoint
    exact fun hz ↦ hx hendpoint hz
  have hphiDeriv := split.hasFDerivAt_oneFaceFourLineChart_equiv
    hr₀r₁ hr₀r₂ hr₁r₂ hord.injective hap hbaseAlpha hbaseSum
      hdet henergy hfixed
  let phiEquiv : SixNodeCubicGcdFourLineSource ≃L[ℝ]
      SixNodeOneFaceWeightChartSpace alpha :=
    split.oneFaceFourLineChartLinearEquiv hr₀r₁ hr₀r₂ hr₁r₂
      hord.injective hap hbaseAlpha hbaseSum hdet henergy hfixed
  have hphiDeriv' : HasFDerivAt phi
      (phiEquiv : SixNodeCubicGcdFourLineSource →L[ℝ]
        SixNodeOneFaceWeightChartSpace alpha) 0 := by
    simpa only [phi, phiEquiv] using hphiDeriv
  have horder : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let psi : SixNodeOneFaceWeightChartSpace alpha →
      SixNodeCubicGcdFourLineSource :=
    hphi.localInverse hphiDeriv' horder
  have hpsi0 : psi 0 = 0 := by
    have himage := hphi.localInverse_apply_image hphiDeriv' horder
    simpa only [psi, hphi0] using himage
  have hpsiSmooth : ContDiffAt ℝ 1 psi 0 := by
    have hinv := hphi.to_localInverse hphiDeriv' horder
    simpa only [psi, hphi0] using hinv
  have hpsiT : Tendsto psi (nhds 0) (nhds 0) := by
    simpa only [hpsi0] using hpsiSmooth.continuousAt.tendsto
  have hright : ∀ᶠ p in nhds (0 : SixNodeOneFaceWeightChartSpace alpha),
      phi (psi p) = p := by
    have hstrict := hphi.hasStrictFDerivAt' hphiDeriv' horder
    have hr := hstrict.eventually_right_inverse
    simpa only [psi, ContDiffAt.localInverse, hphi0] using hr
  have hlowerPull := hpsiT.eventually hlowerFour
  have hupperPull := hpsiT.eventually hupperFour
  have hlowerChart : ∀ᶠ p in nhds
      (sixNodeOneFaceWeightChartOrigin alpha),
      0 ≤ sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p →
        m * sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p ≤
          sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p := by
    have hzero : sixNodeOneFaceWeightChartOrigin alpha = 0 := rfl
    rw [hzero]
    filter_upwards [hlowerPull, hright] with p hp hrightp
    simpa only [lowerCurrent, lowerReturned, phi,
      SixNodeCubicGcdSplitRootData.oneFaceFourLineCurrentLowerNormal,
      SixNodeCubicGcdSplitRootData.oneFaceFourLineReturnedLowerNormal,
      hrightp] using hp
  have hupperChart : ∀ᶠ p in nhds
      (sixNodeOneFaceWeightChartOrigin alpha),
      0 ≤ sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p →
        m * sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p ≤
          sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p := by
    have hzero : sixNodeOneFaceWeightChartOrigin alpha = 0 := rfl
    rw [hzero]
    filter_upwards [hupperPull, hright] with p hp hrightp
    simpa only [upperCurrent, upperReturned, phi,
      SixNodeCubicGcdSplitRootData.oneFaceFourLineCurrentUpperNormal,
      SixNodeCubicGcdSplitRootData.oneFaceFourLineReturnedUpperNormal,
      hrightp] using hp
  let germ : SixNodeOneFaceRawFixedForwardGermData lam base m := {
    alpha := alpha
    pivot := pivot
    base_alpha := hbaseAlpha
    alpha_ne_pivot := hap
    base_sum := hbaseSum
    lower_forward := hlowerChart
    upper_forward := hupperChart }
  exact nonempty_of_oneFaceRawGerm hord data hwSum hwNonneg germ


/-- Upper-deleted four-line closure. -/
theorem nonempty_of_oneFaceSelfDualCubicGcd_of_upperDeletedFourLineClosure
    {lam base : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rhoSeq sigmaSeq rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rhoSeq sigmaSeq rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    {alpha pivot : Fin 6}
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {r₀ r₁ r₂ : ℝ}
    (split : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (square : split.OneFaceFourLineReturnedNormalPairSquareData
      lam base alpha pivot hord.injective hap hbaseAlpha hbaseSum
        hdet henergy hfixed)
    (change : split.OneFaceFourLineCurrentNormalGeneratorChangeData
      lam base alpha pivot hord.injective hap hbaseAlpha hbaseSum
        hdet henergy hfixed)
    (hendpoint : change.HasPositiveUpperDeletedEndpointCoefficients square)
    {m : ℝ} (hm : m < 1) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m) := by
  obtain ⟨pattern⟩ := change.nonempty_positiveEndpointPattern_of_upperDeleted square hendpoint
  exact nonempty_of_oneFaceSelfDualCubicGcd_of_fourLineEndpointPattern
    hord data hwSum hwNonneg hap hbaseAlpha hbaseSum hdet henergy
      hdetNext henergyNext hfixed hK hrs split hr₀r₁ hr₀r₂ hr₁r₂
        square change pattern hm

/-- Lower-deleted four-line closure. -/
theorem nonempty_of_oneFaceSelfDualCubicGcd_of_lowerDeletedFourLineClosure
    {lam base : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rhoSeq sigmaSeq rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rhoSeq sigmaSeq rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    {alpha pivot : Fin 6}
    (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {r₀ r₁ r₂ : ℝ}
    (split : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂) (hr₁r₂ : r₁ ≠ r₂)
    (square : split.OneFaceFourLineReturnedNormalPairSquareData
      lam base alpha pivot hord.injective hap hbaseAlpha hbaseSum
        hdet henergy hfixed)
    (change : split.OneFaceFourLineCurrentNormalGeneratorChangeData
      lam base alpha pivot hord.injective hap hbaseAlpha hbaseSum
        hdet henergy hfixed)
    (hendpoint : change.HasPositiveLowerDeletedEndpointCoefficients square)
    {m : ℝ} (hm : m < 1) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m) := by
  obtain ⟨pattern⟩ := change.nonempty_positiveEndpointPattern_of_lowerDeleted square hendpoint
  exact nonempty_of_oneFaceSelfDualCubicGcd_of_fourLineEndpointPattern
    hord data hwSum hwNonneg hap hbaseAlpha hbaseSum hdet henergy
      hdetNext henergyNext hfixed hK hrs split hr₀r₁ hr₀r₂ hr₁r₂
        square change pattern hm



end SixNodeClusterSubsequenceFixedForwardData

end

end ProofProject
