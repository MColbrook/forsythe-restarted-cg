module

public import ProofProject.SixNodePositiveCubicGcdFourLineSquare
public import ProofProject.SixNodePositiveTangentFixedForwardSampling

@[expose] public section


/-!
# Positive cubic-gcd fixed-forward closure from the four-line normal ideal

The four allocation lines already give ordinary-square decompositions in
the complete-intersection generators

`g₀=((b-c-d)*b)` and `g₁=c*d`.

This module treats the hypothesis: a continuous change
from these two generators to the two current moving normals, and
positivity of the two opposite coefficients after that change. Everything
-- Substitution of generators, the fixed-multiplier estimate,
transport through the four-line probability chart, and sampling
along a normalized pseudo-orbit -- is proved here.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 6000000

/-- The first complete-intersection generator in four-line coordinates. -/
def sixNodePositiveCubicGcdFourLinePrimaryGenerator
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  (x.2 - x.1.1.2 - x.1.2) * x.2

/-- The second complete-intersection generator in four-line coordinates. -/
def sixNodePositiveCubicGcdFourLineOppositeGenerator
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  x.1.1.2 * x.1.2

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Current lower moving normal pulled back to the four-line chart. -/
def positiveFourLineCurrentLowerNormal
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  sixNodePositiveTangentCurrentLowerNormal lam base
    (d.positiveRootKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed
        (sixNodeCubicGcdFourLineToRootK x))

/-- Current upper moving normal pulled back to the four-line chart. -/
def positiveFourLineCurrentUpperNormal
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  sixNodePositiveTangentCurrentUpperNormal lam base
    (d.positiveRootKProbabilityTangentChart
      hlam hbasePos hbaseSum hbaseFixed
        (sixNodeCubicGcdFourLineToRootK x))

/-- A continuous local expression of the two four-line generators in the
two current moving normals. This is the exact generator-change
part of the positive cubic-gcd residual. -/
structure PositiveFourLineCurrentNormalGeneratorChangeData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) where
  primaryLower : SixNodeCubicGcdFourLineSource → ℝ
  primaryUpper : SixNodeCubicGcdFourLineSource → ℝ
  oppositeLower : SixNodeCubicGcdFourLineSource → ℝ
  oppositeUpper : SixNodeCubicGcdFourLineSource → ℝ
  primaryLower_continuousAt : ContinuousAt primaryLower 0
  primaryUpper_continuousAt : ContinuousAt primaryUpper 0
  oppositeLower_continuousAt : ContinuousAt oppositeLower 0
  oppositeUpper_continuousAt : ContinuousAt oppositeUpper 0
  primary_eq : ∀ᶠ x in nhds 0,
    sixNodePositiveCubicGcdFourLinePrimaryGenerator x =
      primaryLower x * d.positiveFourLineCurrentLowerNormal
          lam base hlam hbasePos hbaseSum hbaseFixed x +
        primaryUpper x * d.positiveFourLineCurrentUpperNormal
          lam base hlam hbasePos hbaseSum hbaseFixed x
  opposite_eq : ∀ᶠ x in nhds 0,
    sixNodePositiveCubicGcdFourLineOppositeGenerator x =
      oppositeLower x * d.positiveFourLineCurrentLowerNormal
          lam base hlam hbasePos hbaseSum hbaseFixed x +
        oppositeUpper x * d.positiveFourLineCurrentUpperNormal
          lam base hlam hbasePos hbaseSum hbaseFixed x

namespace PositiveFourLineCurrentNormalGeneratorChangeData

variable {lam base : Fin 6 → ℝ}
variable {hlam : Function.Injective lam} {hbasePos : ∀ i, 0 < base i}
variable {hbaseSum : ∑ i : Fin 6, base i = 1}
variable {hbaseFixed : sixNodeCanonicalCubic lam base *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
    sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)}
variable {d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂}

/-- Pure-upper coefficient after substituting the current-normal pair into
a lower four-line square. -/
def lowerOppositeCoefficient
    (change : PositiveFourLineCurrentNormalGeneratorChangeData d lam base
      hlam hbasePos hbaseSum hbaseFixed)
    (quad cross opposite : SixNodeCubicGcdFourLineSource → ℝ)
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  change.primaryUpper x ^ 2 * quad x +
    change.primaryUpper x * change.oppositeUpper x * cross x +
    change.oppositeUpper x ^ 2 * opposite x

/-- Pure-lower coefficient after substituting the current-normal pair into
an upper four-line square. -/
def upperOppositeCoefficient
    (change : PositiveFourLineCurrentNormalGeneratorChangeData d lam base
      hlam hbasePos hbaseSum hbaseFixed)
    (quad cross opposite : SixNodeCubicGcdFourLineSource → ℝ)
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  change.primaryLower x ^ 2 * quad x +
    change.primaryLower x * change.oppositeLower x * cross x +
    change.oppositeLower x ^ 2 * opposite x

/-- The collision-limit curvature input at its smallest useful boundary:
every continuous four-line square furnished by the allocation argument has
positive opposite coefficient after the displayed generator change. -/
def HasPositiveOppositeCoefficients
    (change : PositiveFourLineCurrentNormalGeneratorChangeData d lam base
      hlam hbasePos hbaseSum hbaseFixed) : Prop :=
  ∀ lowerQuad lowerCross lowerOpposite
      upperQuad upperCross upperOpposite :
        SixNodeCubicGcdFourLineSource → ℝ,
    ContDiffAt ℝ 0 lowerQuad 0 →
    ContDiffAt ℝ 0 lowerCross 0 →
    ContDiffAt ℝ 0 lowerOpposite 0 →
    ContDiffAt ℝ 0 upperQuad 0 →
    ContDiffAt ℝ 0 upperCross 0 →
    ContDiffAt ℝ 0 upperOpposite 0 →
    (∀ᶠ x in nhds 0,
      d.positiveFourLineLowerIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed x =
        sixNodePositiveCubicGcdFourLinePrimaryGenerator x ^ 2 *
            lowerQuad x +
          sixNodePositiveCubicGcdFourLinePrimaryGenerator x *
              sixNodePositiveCubicGcdFourLineOppositeGenerator x *
            lowerCross x +
          sixNodePositiveCubicGcdFourLineOppositeGenerator x ^ 2 *
            lowerOpposite x) →
    (∀ᶠ x in nhds 0,
      d.positiveFourLineUpperIncrement
          lam base hlam hbasePos hbaseSum hbaseFixed x =
        sixNodePositiveCubicGcdFourLinePrimaryGenerator x ^ 2 *
            upperQuad x +
          sixNodePositiveCubicGcdFourLinePrimaryGenerator x *
              sixNodePositiveCubicGcdFourLineOppositeGenerator x *
            upperCross x +
          sixNodePositiveCubicGcdFourLineOppositeGenerator x ^ 2 *
            upperOpposite x) →
    0 < change.lowerOppositeCoefficient
        lowerQuad lowerCross lowerOpposite 0 ∧
      0 < change.upperOppositeCoefficient
        upperQuad upperCross upperOpposite 0

end PositiveFourLineCurrentNormalGeneratorChangeData

end SixNodeCubicGcdSplitRootData

/-! ## Closure of the cubic common-factor case -/

namespace SixNodeClusterSubsequenceFixedForwardData

/-- Positive self-dual fixed-forward control from exactly the remaining
four-line generator-change and curvature-sign inputs.

The theorem constructs the four-line ordinary squares, changes generators,
applies the fixed-multiplier barrier, transports the result through the
local four-line probability chart, and samples the supplied normalized
pseudo-orbit. -/
theorem nonempty_of_positiveSelfDualCubicGcd_of_fourLineClosure
    {lam base : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rhoSeq sigmaSeq rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rhoSeq sigmaSeq rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    {r₀ r₁ r₂ : ℝ}
    (split : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    (hPzero : split.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (change : split.PositiveFourLineCurrentNormalGeneratorChangeData
      lam base hord.injective hbasePos hbaseSum hbaseFixed)
    (hcurvature : change.HasPositiveOppositeCoefficients)
    {m : ℝ} (hm : m < 1) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m) := by
  obtain ⟨hlowerSquare, hupperSquare⟩ :=
    split.exists_positiveFourLineMovingNormal_pair_sq_decompositions
      hord.injective hbasePos hbaseSum hbaseFixed hPzero hself hK hrs
  obtain ⟨lowerQuad, lowerCross, lowerOpposite,
      hlowerQuad, hlowerCross, hlowerOpposite, hlowerDecompRaw⟩ :=
    hlowerSquare
  obtain ⟨upperQuad, upperCross, upperOpposite,
      hupperQuad, hupperCross, hupperOpposite, hupperDecompRaw⟩ :=
    hupperSquare
  have hlowerDecomp : ∀ᶠ x in nhds 0,
      split.positiveFourLineLowerIncrement
          lam base hord.injective hbasePos hbaseSum hbaseFixed x =
        sixNodePositiveCubicGcdFourLinePrimaryGenerator x ^ 2 *
            lowerQuad x +
          sixNodePositiveCubicGcdFourLinePrimaryGenerator x *
              sixNodePositiveCubicGcdFourLineOppositeGenerator x *
            lowerCross x +
          sixNodePositiveCubicGcdFourLineOppositeGenerator x ^ 2 *
            lowerOpposite x := by
    simpa only [sixNodePositiveCubicGcdFourLinePrimaryGenerator,
      sixNodePositiveCubicGcdFourLineOppositeGenerator] using
        hlowerDecompRaw
  have hupperDecomp : ∀ᶠ x in nhds 0,
      split.positiveFourLineUpperIncrement
          lam base hord.injective hbasePos hbaseSum hbaseFixed x =
        sixNodePositiveCubicGcdFourLinePrimaryGenerator x ^ 2 *
            upperQuad x +
          sixNodePositiveCubicGcdFourLinePrimaryGenerator x *
              sixNodePositiveCubicGcdFourLineOppositeGenerator x *
            upperCross x +
          sixNodePositiveCubicGcdFourLineOppositeGenerator x ^ 2 *
            upperOpposite x := by
    simpa only [sixNodePositiveCubicGcdFourLinePrimaryGenerator,
      sixNodePositiveCubicGcdFourLineOppositeGenerator] using
        hupperDecompRaw
  obtain ⟨hlowerBPos, hupperBPos⟩ := hcurvature
    lowerQuad lowerCross lowerOpposite upperQuad upperCross upperOpposite
      hlowerQuad hlowerCross hlowerOpposite
        hupperQuad hupperCross hupperOpposite hlowerDecomp hupperDecomp
  let lowerCurrent : SixNodeCubicGcdFourLineSource → ℝ :=
    split.positiveFourLineCurrentLowerNormal
      lam base hord.injective hbasePos hbaseSum hbaseFixed
  let upperCurrent : SixNodeCubicGcdFourLineSource → ℝ :=
    split.positiveFourLineCurrentUpperNormal
      lam base hord.injective hbasePos hbaseSum hbaseFixed
  let lowerA : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    change.primaryLower x ^ 2 * lowerQuad x +
      change.primaryLower x * change.oppositeLower x * lowerCross x +
      change.oppositeLower x ^ 2 * lowerOpposite x
  let lowerMixed : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    2 * change.primaryLower x * change.primaryUpper x * lowerQuad x +
      (change.primaryLower x * change.oppositeUpper x +
          change.primaryUpper x * change.oppositeLower x) * lowerCross x +
      2 * change.oppositeLower x * change.oppositeUpper x * lowerOpposite x
  let lowerB : SixNodeCubicGcdFourLineSource → ℝ :=
    change.lowerOppositeCoefficient lowerQuad lowerCross lowerOpposite
  let upperA : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    change.primaryUpper x ^ 2 * upperQuad x +
      change.primaryUpper x * change.oppositeUpper x * upperCross x +
      change.oppositeUpper x ^ 2 * upperOpposite x
  let upperMixed : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    2 * change.primaryUpper x * change.primaryLower x * upperQuad x +
      (change.primaryUpper x * change.oppositeLower x +
          change.primaryLower x * change.oppositeUpper x) * upperCross x +
      2 * change.oppositeUpper x * change.oppositeLower x * upperOpposite x
  let upperB : SixNodeCubicGcdFourLineSource → ℝ :=
    change.upperOppositeCoefficient upperQuad upperCross upperOpposite
  have hlowerA : ContinuousAt lowerA 0 := by
    dsimp only [lowerA]
    exact (((change.primaryLower_continuousAt.pow 2).mul
      hlowerQuad.continuousAt).add
        ((change.primaryLower_continuousAt.mul
          change.oppositeLower_continuousAt).mul
            hlowerCross.continuousAt)).add
      ((change.oppositeLower_continuousAt.pow 2).mul
        hlowerOpposite.continuousAt)
  have hlowerMixed : ContinuousAt lowerMixed 0 := by
    dsimp only [lowerMixed]
    exact ((((continuousAt_const.mul
      change.primaryLower_continuousAt).mul
        change.primaryUpper_continuousAt).mul
          hlowerQuad.continuousAt).add
      (((change.primaryLower_continuousAt.mul
          change.oppositeUpper_continuousAt).add
        (change.primaryUpper_continuousAt.mul
          change.oppositeLower_continuousAt)).mul
            hlowerCross.continuousAt)).add
      (((continuousAt_const.mul
        change.oppositeLower_continuousAt).mul
          change.oppositeUpper_continuousAt).mul
            hlowerOpposite.continuousAt)
  have hlowerB : ContinuousAt lowerB 0 := by
    dsimp only [lowerB,
      SixNodeCubicGcdSplitRootData.PositiveFourLineCurrentNormalGeneratorChangeData.lowerOppositeCoefficient]
    exact (((change.primaryUpper_continuousAt.pow 2).mul
      hlowerQuad.continuousAt).add
        ((change.primaryUpper_continuousAt.mul
          change.oppositeUpper_continuousAt).mul
            hlowerCross.continuousAt)).add
      ((change.oppositeUpper_continuousAt.pow 2).mul
        hlowerOpposite.continuousAt)
  have hupperA : ContinuousAt upperA 0 := by
    dsimp only [upperA]
    exact (((change.primaryUpper_continuousAt.pow 2).mul
      hupperQuad.continuousAt).add
        ((change.primaryUpper_continuousAt.mul
          change.oppositeUpper_continuousAt).mul
            hupperCross.continuousAt)).add
      ((change.oppositeUpper_continuousAt.pow 2).mul
        hupperOpposite.continuousAt)
  have hupperMixed : ContinuousAt upperMixed 0 := by
    dsimp only [upperMixed]
    exact ((((continuousAt_const.mul
      change.primaryUpper_continuousAt).mul
        change.primaryLower_continuousAt).mul
          hupperQuad.continuousAt).add
      (((change.primaryUpper_continuousAt.mul
          change.oppositeLower_continuousAt).add
        (change.primaryLower_continuousAt.mul
          change.oppositeUpper_continuousAt)).mul
            hupperCross.continuousAt)).add
      (((continuousAt_const.mul
        change.oppositeUpper_continuousAt).mul
          change.oppositeLower_continuousAt).mul
            hupperOpposite.continuousAt)
  have hupperB : ContinuousAt upperB 0 := by
    dsimp only [upperB,
      SixNodeCubicGcdSplitRootData.PositiveFourLineCurrentNormalGeneratorChangeData.upperOppositeCoefficient]
    exact (((change.primaryLower_continuousAt.pow 2).mul
      hupperQuad.continuousAt).add
        ((change.primaryLower_continuousAt.mul
          change.oppositeLower_continuousAt).mul
            hupperCross.continuousAt)).add
      ((change.oppositeLower_continuousAt.pow 2).mul
        hupperOpposite.continuousAt)
  have hlowerIntrinsic : ∀ᶠ x in nhds 0,
      split.positiveFourLineLowerIncrement
          lam base hord.injective hbasePos hbaseSum hbaseFixed x =
        lowerCurrent x ^ 2 * lowerA x +
          lowerCurrent x * upperCurrent x * lowerMixed x +
          upperCurrent x ^ 2 * lowerB x := by
    filter_upwards [hlowerDecomp, change.primary_eq,
      change.opposite_eq] with x hx hp ho
    rw [hp, ho] at hx
    rw [hx]
    dsimp only [lowerA, lowerMixed, lowerB,
      SixNodeCubicGcdSplitRootData.PositiveFourLineCurrentNormalGeneratorChangeData.lowerOppositeCoefficient]
    ring
  have hupperIntrinsic : ∀ᶠ x in nhds 0,
      split.positiveFourLineUpperIncrement
          lam base hord.injective hbasePos hbaseSum hbaseFixed x =
        upperCurrent x ^ 2 * upperA x +
          upperCurrent x * lowerCurrent x * upperMixed x +
          lowerCurrent x ^ 2 * upperB x := by
    filter_upwards [hupperDecomp, change.primary_eq,
      change.opposite_eq] with x hx hp ho
    rw [hp, ho] at hx
    rw [hx]
    dsimp only [upperA, upperMixed, upperB,
      SixNodeCubicGcdSplitRootData.PositiveFourLineCurrentNormalGeneratorChangeData.upperOppositeCoefficient]
    ring
  let phi : SixNodeCubicGcdFourLineSource → SixNodeProbabilityTangent :=
    fun x ↦ split.positiveRootKProbabilityTangentChart
      hord.injective hbasePos hbaseSum hbaseFixed
        (sixNodeCubicGcdFourLineToRootK x)
  have hphi : ContDiffAt ℝ 1 phi 0 := by
    have hinner : ContDiffAt ℝ 1 sixNodeCubicGcdFourLineToRootK 0 :=
      (contDiff_sixNodeCubicGcdFourLineToRootK 1).contDiffAt
    have houter : ContDiffAt ℝ 1
        (split.positiveRootKProbabilityTangentChart
          hord.injective hbasePos hbaseSum hbaseFixed)
        (sixNodeCubicGcdFourLineToRootK 0) := by
      rw [sixNodeCubicGcdFourLineToRootK_zero]
      exact (split.positiveRootKProbabilityTangentChart_contDiffAt_twelve
        hord.injective hbasePos hbaseSum hbaseFixed).of_le (by norm_num)
    exact houter.comp 0 hinner
  have hphi0 : phi 0 = 0 := by
    simp [phi]
  obtain ⟨hlowerCurrentT, hupperCurrentT⟩ :=
    contDiffAt_sixNodePositiveTangentCurrentNormals
      hord.injective hbasePos hbaseFixed hK hrs
  have hlowerCurrent : ContinuousAt lowerCurrent 0 := by
    have hlowerOuter : ContDiffAt ℝ 1
        (sixNodePositiveTangentCurrentLowerNormal lam base) (phi 0) := by
      rw [hphi0]
      exact hlowerCurrentT.of_le (by norm_num)
    have hcomp := hlowerOuter.comp 0 hphi
    change ContinuousAt
      (sixNodePositiveTangentCurrentLowerNormal lam base ∘ phi) 0
    exact hcomp.continuousAt
  have hupperCurrent : ContinuousAt upperCurrent 0 := by
    have hupperOuter : ContDiffAt ℝ 1
        (sixNodePositiveTangentCurrentUpperNormal lam base) (phi 0) := by
      rw [hphi0]
      exact hupperCurrentT.of_le (by norm_num)
    have hcomp := hupperOuter.comp 0 hphi
    change ContinuousAt
      (sixNodePositiveTangentCurrentUpperNormal lam base ∘ phi) 0
    exact hcomp.continuousAt
  have hnormalBase :=
    (sixNode_explicit_fixedSheet_base_coordinates
      hord.injective hbasePos hbaseFixed).2.2
  have hnormalCoeff :
      sixNodeExplicitFactorNormalCoefficients lam base = 0 := by
    funext j
    simp [sixNodeExplicitFactorNormalCoefficients, hnormalBase]
  have hlowerCurrent0 : lowerCurrent 0 = 0 := by
    simp [lowerCurrent,
      SixNodeCubicGcdSplitRootData.positiveFourLineCurrentLowerNormal,
      sixNodePositiveTangentCurrentLowerNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentLowerNormal, hnormalCoeff]
  have hupperCurrent0 : upperCurrent 0 = 0 := by
    simp [upperCurrent,
      SixNodeCubicGcdSplitRootData.positiveFourLineCurrentUpperNormal,
      sixNodePositiveTangentCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeCleanFactorCoordinateCurrentUpperNormal, hnormalCoeff]
  let lowerReturned : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    sixNodePositiveTangentReturnedLowerNormal lam base (phi x)
  let upperReturned : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    sixNodePositiveTangentReturnedUpperNormal lam base (phi x)
  have hlowerJet : ∀ᶠ x in nhds 0,
      lowerReturned x = lowerCurrent x * (1 : ℝ) +
        lowerCurrent x ^ 2 * lowerA x +
        lowerCurrent x * upperCurrent x * lowerMixed x +
        upperCurrent x ^ 2 * lowerB x := by
    filter_upwards [hlowerIntrinsic] with x hx
    have hinc : split.positiveFourLineLowerIncrement
          lam base hord.injective hbasePos hbaseSum hbaseFixed x =
        lowerReturned x - lowerCurrent x := by
      rfl
    rw [hinc] at hx
    linarith
  have hupperJet : ∀ᶠ x in nhds 0,
      upperReturned x = upperCurrent x * (1 : ℝ) +
        upperCurrent x ^ 2 * upperA x +
        upperCurrent x * lowerCurrent x * upperMixed x +
        lowerCurrent x ^ 2 * upperB x := by
    filter_upwards [hupperIntrinsic] with x hx
    have hinc : split.positiveFourLineUpperIncrement
          lam base hord.injective hbasePos hbaseSum hbaseFixed x =
        upperReturned x - upperCurrent x := by
      rfl
    rw [hinc] at hx
    linarith
  have hlowerFour :=
    eventually_fixedMultiplier_forward_of_intrinsicSquareJet
      hlowerCurrent hlowerCurrent0 hupperCurrent hupperCurrent0
        continuousAt_const rfl hlowerA hlowerMixed hlowerB
          (by simpa only [lowerB] using hlowerBPos) hm hlowerJet
  have hupperFour :=
    eventually_fixedMultiplier_forward_of_intrinsicSquareJet
      hupperCurrent hupperCurrent0 hlowerCurrent hlowerCurrent0
        continuousAt_const rfl hupperA hupperMixed hupperB
          (by simpa only [upperB] using hupperBPos) hm hupperJet
  have hphiDeriv :=
    split.hasFDerivAt_positiveFourLineProbabilityTangentChart_equiv
      hr₀r₁ hr₀r₂ hr₁r₂
        hord.injective hbasePos hbaseSum hbaseFixed
  let phiEquiv : SixNodeCubicGcdFourLineSource ≃L[ℝ]
      SixNodeProbabilityTangent :=
    split.positiveFourLineProbabilityTangentLinearEquiv
      hr₀r₁ hr₀r₂ hr₁r₂
        hord.injective hbasePos hbaseSum hbaseFixed
  have hphiDeriv' : HasFDerivAt phi
      (phiEquiv : SixNodeCubicGcdFourLineSource →L[ℝ]
        SixNodeProbabilityTangent) 0 := by
    simpa only [phi, phiEquiv] using hphiDeriv
  have horder : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let psi : SixNodeProbabilityTangent → SixNodeCubicGcdFourLineSource :=
    hphi.localInverse hphiDeriv' horder
  have hpsi0 : psi 0 = 0 := by
    have himage := hphi.localInverse_apply_image hphiDeriv' horder
    simpa only [psi, hphi0] using himage
  have hpsiSmooth : ContDiffAt ℝ 1 psi 0 := by
    have hinv := hphi.to_localInverse hphiDeriv' horder
    simpa only [psi, hphi0] using hinv
  have hpsiT : Tendsto psi (nhds 0) (nhds 0) := by
    simpa only [hpsi0] using hpsiSmooth.continuousAt.tendsto
  have hright : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      phi (psi z) = z := by
    have hstrict := hphi.hasStrictFDerivAt' hphiDeriv' horder
    have hr := hstrict.eventually_right_inverse
    simpa only [psi, ContDiffAt.localInverse, hphi0] using hr
  have hlowerPull := hpsiT.eventually hlowerFour
  have hupperPull := hpsiT.eventually hupperFour
  have hlowerTangent : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      0 ≤ sixNodePositiveTangentCurrentLowerNormal lam base z →
        m * sixNodePositiveTangentCurrentLowerNormal lam base z ≤
          sixNodePositiveTangentReturnedLowerNormal lam base z := by
    filter_upwards [hlowerPull, hright] with z hz hrightz
    simpa only [lowerCurrent, lowerReturned, phi,
      SixNodeCubicGcdSplitRootData.positiveFourLineCurrentLowerNormal,
      hrightz] using hz
  have hupperTangent : ∀ᶠ z in nhds (0 : SixNodeProbabilityTangent),
      0 ≤ sixNodePositiveTangentCurrentUpperNormal lam base z →
        m * sixNodePositiveTangentCurrentUpperNormal lam base z ≤
          sixNodePositiveTangentReturnedUpperNormal lam base z := by
    filter_upwards [hupperPull, hright] with z hz hrightz
    simpa only [upperCurrent, upperReturned, phi,
      SixNodeCubicGcdSplitRootData.positiveFourLineCurrentUpperNormal,
      hrightz] using hz
  exact nonempty_of_positiveTangentFixedForwardGerms
    hord data hwSum hbaseSum hlowerTangent hupperTangent

end SixNodeClusterSubsequenceFixedForwardData

end

end ProofProject
