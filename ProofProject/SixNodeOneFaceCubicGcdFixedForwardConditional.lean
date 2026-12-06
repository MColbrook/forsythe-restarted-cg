module

public import ProofProject.SixNodeOneFaceCubicGcdFourLineChart
public import ProofProject.SixNodeOneFaceFixedMultiplierBarrier
public import ProofProject.SixNodeOneFaceFixedForwardCompactness

@[expose] public section


/-!
# One-face self-dual fixed-forward closure in signed four-line coordinates

This file mirrors the positive cubic-gcd four-line transfer on the signed
one-face chart. The local ordinary-square theorem is kept as an explicit
input. The remaining steps -- change of generators, endpoint
factorization of the opposite coefficients, the one-face fixed-multiplier
barrier, inverse-chart transport, and pseudo-orbit sampling -- are proved
here.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 7000000

/-- First complete-intersection generator in the signed one-face four-line
coordinates. -/
def sixNodeOneFaceCubicGcdFourLinePrimaryGenerator
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  (x.2 - x.1.1.2 - x.1.2) * x.2

/-- Second complete-intersection generator in the signed one-face four-line
coordinates. -/
def sixNodeOneFaceCubicGcdFourLineOppositeGenerator
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  x.1.1.2 * x.1.2

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Current lower moving normal pulled back to the signed one-face
four-line chart. -/
def oneFaceFourLineCurrentLowerNormal
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot
    (d.oneFaceFourLineChart hlam hap hbaseAlpha hsum hdet henergy hfixed x)

/-- Current upper moving normal pulled back to the signed one-face
four-line chart. -/
def oneFaceFourLineCurrentUpperNormal
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot
    (d.oneFaceFourLineChart hlam hap hbaseAlpha hsum hdet henergy hfixed x)

/-- Returned lower moving normal pulled back to the signed one-face
four-line chart. -/
def oneFaceFourLineReturnedLowerNormal
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot
    (d.oneFaceFourLineChart hlam hap hbaseAlpha hsum hdet henergy hfixed x)

/-- Returned upper moving normal pulled back to the signed one-face
four-line chart. -/
def oneFaceFourLineReturnedUpperNormal
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot
    (d.oneFaceFourLineChart hlam hap hbaseAlpha hsum hdet henergy hfixed x)

/-- Returned-minus-current lower normal in signed four-line coordinates. -/
def oneFaceFourLineLowerIncrement
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  d.oneFaceFourLineReturnedLowerNormal lam base alpha pivot
      hlam hap hbaseAlpha hsum hdet henergy hfixed x -
    d.oneFaceFourLineCurrentLowerNormal lam base alpha pivot
      hlam hap hbaseAlpha hsum hdet henergy hfixed x

/-- Returned-minus-current upper normal in signed four-line coordinates. -/
def oneFaceFourLineUpperIncrement
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  d.oneFaceFourLineReturnedUpperNormal lam base alpha pivot
      hlam hap hbaseAlpha hsum hdet henergy hfixed x -
    d.oneFaceFourLineCurrentUpperNormal lam base alpha pivot
      hlam hap hbaseAlpha hsum hdet henergy hfixed x

/-- The exact abstract ordinary-square interface consumed by the boundary
transfer.  A concrete allocation theorem need only furnish these six
continuous coefficients and the two displayed eventual identities. -/
structure OneFaceFourLineReturnedNormalPairSquareData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) where
  lowerQuad : SixNodeCubicGcdFourLineSource → ℝ
  lowerCross : SixNodeCubicGcdFourLineSource → ℝ
  lowerOpposite : SixNodeCubicGcdFourLineSource → ℝ
  upperQuad : SixNodeCubicGcdFourLineSource → ℝ
  upperCross : SixNodeCubicGcdFourLineSource → ℝ
  upperOpposite : SixNodeCubicGcdFourLineSource → ℝ
  lowerQuad_continuousAt : ContinuousAt lowerQuad 0
  lowerCross_continuousAt : ContinuousAt lowerCross 0
  lowerOpposite_continuousAt : ContinuousAt lowerOpposite 0
  upperQuad_continuousAt : ContinuousAt upperQuad 0
  upperCross_continuousAt : ContinuousAt upperCross 0
  upperOpposite_continuousAt : ContinuousAt upperOpposite 0
  lower_square : ∀ᶠ x in nhds 0,
    d.oneFaceFourLineLowerIncrement lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed x =
      sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x ^ 2 * lowerQuad x +
        sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x *
            sixNodeOneFaceCubicGcdFourLineOppositeGenerator x * lowerCross x +
        sixNodeOneFaceCubicGcdFourLineOppositeGenerator x ^ 2 *
          lowerOpposite x
  upper_square : ∀ᶠ x in nhds 0,
    d.oneFaceFourLineUpperIncrement lam base alpha pivot
        hlam hap hbaseAlpha hsum hdet henergy hfixed x =
      sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x ^ 2 * upperQuad x +
        sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x *
            sixNodeOneFaceCubicGcdFourLineOppositeGenerator x * upperCross x +
        sixNodeOneFaceCubicGcdFourLineOppositeGenerator x ^ 2 *
          upperOpposite x

/-- Continuous change from the algebraic four-line generators to the two
current moving normals in the signed one-face chart. -/
structure OneFaceFourLineCurrentNormalGeneratorChangeData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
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
    sixNodeOneFaceCubicGcdFourLinePrimaryGenerator x =
      primaryLower x * d.oneFaceFourLineCurrentLowerNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed x +
        primaryUpper x * d.oneFaceFourLineCurrentUpperNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed x
  opposite_eq : ∀ᶠ x in nhds 0,
    sixNodeOneFaceCubicGcdFourLineOppositeGenerator x =
      oppositeLower x * d.oneFaceFourLineCurrentLowerNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed x +
        oppositeUpper x * d.oneFaceFourLineCurrentUpperNormal
          lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed x

namespace OneFaceFourLineCurrentNormalGeneratorChangeData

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

/-- Pure-upper coefficient in the transformed lower square. -/
def lowerOppositeCoefficient
    (change : OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (square : OneFaceFourLineReturnedNormalPairSquareData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  change.primaryUpper x ^ 2 * square.lowerQuad x +
    change.primaryUpper x * change.oppositeUpper x * square.lowerCross x +
    change.oppositeUpper x ^ 2 * square.lowerOpposite x

/-- Pure-lower coefficient in the transformed upper square. -/
def upperOppositeCoefficient
    (change : OneFaceFourLineCurrentNormalGeneratorChangeData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (square : OneFaceFourLineReturnedNormalPairSquareData d
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  change.primaryLower x ^ 2 * square.upperQuad x +
    change.primaryLower x * change.oppositeLower x * square.upperCross x +
    change.oppositeLower x ^ 2 * square.upperOpposite x

/-- Boundary curvature/colon input in its downstream-normalized form.  The
two transformed opposite coefficients are the physical missing weight
(the square of the signed chart coordinate) times continuous positive
units. -/
def HasPositiveEndpointOppositeCoefficients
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
      change.upperOppositeCoefficient square x =
        (d.oneFaceFourLineChart
          hlam hap hbaseAlpha hsum hdet henergy hfixed x).2 ^ 2 *
            upperUnit x)

end OneFaceFourLineCurrentNormalGeneratorChangeData

end SixNodeCubicGcdSplitRootData

/-! ## fixed-forward transfer -/

namespace SixNodeClusterSubsequenceFixedForwardData

/-- A signed one-face four-line pair square, generator change, and positive
endpoint factorization imply the exact fixed-forward subsequence datum. -/
theorem nonempty_of_oneFaceSelfDualCubicGcd_of_fourLineClosure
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
    (hendpoint : change.HasPositiveEndpointOppositeCoefficients square)
    {m : ℝ} (hm : m < 1) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m) := by
  obtain ⟨lowerUnit, upperUnit, hlowerUnit, hupperUnit,
    hlowerUnitPos, hupperUnitPos, hlowerFactor, hupperFactor⟩ := hendpoint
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
  let endpoint : SixNodeCubicGcdFourLineSource → ℝ := fun x ↦
    (phi x).2 ^ 2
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
          endpoint x * upperCurrent x ^ 2 * lowerUnit x := by
    filter_upwards [square.lower_square, change.primary_eq,
      change.opposite_eq, hlowerFactor] with x hx hp ho hfactor
    rw [hp, ho] at hx
    rw [hx]
    change change.lowerOppositeCoefficient square x =
      (phi x).2 ^ 2 * lowerUnit x at hfactor
    have hfactor' : (phi x).2 ^ 2 * upperCurrent x ^ 2 * lowerUnit x =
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
          endpoint x * lowerCurrent x ^ 2 * upperUnit x := by
    filter_upwards [square.upper_square, change.primary_eq,
      change.opposite_eq, hupperFactor] with x hx hp ho hfactor
    rw [hp, ho] at hx
    rw [hx]
    change change.upperOppositeCoefficient square x =
      (phi x).2 ^ 2 * upperUnit x at hfactor
    have hfactor' : (phi x).2 ^ 2 * lowerCurrent x ^ 2 * upperUnit x =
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
        endpoint x * upperCurrent x ^ 2 * lowerUnit x := by
    filter_upwards [hlowerIntrinsic] with x hx
    change lowerReturned x - lowerCurrent x = _ at hx
    linarith
  have hupperJet : ∀ᶠ x in nhds 0,
      upperReturned x = upperCurrent x * (1 : ℝ) +
        upperCurrent x ^ 2 * upperA x +
        upperCurrent x * lowerCurrent x * upperMixed x +
        endpoint x * lowerCurrent x ^ 2 * upperUnit x := by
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
    filter_upwards [hlowerFourRaw] with x hx
    exact fun hz ↦ hx (sq_nonneg _) hz
  have hupperFour : ∀ᶠ x in nhds 0,
      0 ≤ upperCurrent x → m * upperCurrent x ≤ upperReturned x := by
    filter_upwards [hupperFourRaw] with x hx
    exact fun hz ↦ hx (sq_nonneg _) hz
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

end SixNodeClusterSubsequenceFixedForwardData

end

end ProofProject
