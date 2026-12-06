module

public import ProofProject.SixNodePositiveQuadraticGcdMixedAllocationAxes
public import ProofProject.SixNodePositiveQuadraticGcdRankOneConormal

@[expose] public section


/-!
# Positive quadratic-gcd crossing-axis curves

The free-quadratic same and mixed allocations are identified with the two
coordinate axes of the positive crossed `(P,K)` local inverse.  In
particular both current moving-root normals vanish on both axes.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 6000000

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

noncomputable def positiveSameFreeKCurve
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (p : SixNodePositiveQuadraticGcdAxisParameter) :
    SixNodeProbabilityTangent :=
  sixNodeProbabilityTangentOfWeight base
    (d.positiveSameFreeKWeight lam base p) hbaseSum
    (sum_sixNodeFixedFactorWeight_eq_one hlam
      (sixNodePositiveFreeRecoveredQuadratic_isMonicOfDegree
        lam base ![p.1.1, p.1.2])
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root p.2)))

@[simp] theorem sixNodeProbabilityAffineChart_positiveSameFreeKCurve
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (p : SixNodePositiveQuadraticGcdAxisParameter) :
    sixNodeProbabilityAffineChart base
      (d.positiveSameFreeKCurve hlam hbaseSum p) =
        d.positiveSameFreeKWeight lam base p := by
  exact sixNodeProbabilityAffineChart_tangentOfWeight _ _ _ _

theorem tendsto_positiveSameFreeKCurve
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    Tendsto (d.positiveSameFreeKCurve hlam hbaseSum) (nhds 0) (nhds 0) := by
  let W := d.positiveSameFreeKWeight lam base
  have hKbase : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hbasePos
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbasePos
  have henergy :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hbasePos).ne'
  have hWzero : W 0 = base := by
    change sixNodeFixedFactorWeight lam
      (sixNodePositiveFreeRecoveredQuadratic lam base 0)
      (sixNodeQuadraticGcdSameRight (d.root 0)) = base
    rw [sixNodePositiveFreeRecoveredQuadratic_zero hKbase, hQzero]
    exact sixNodeFixedFactorWeight_explicit_eq_of_regular
      hlam hdet henergy hbaseFixed
  have hWt : Tendsto W (nhds 0) (nhds base) := by
    have hWt0 :=
      (d.positiveSameFreeKWeight_contDiffAt lam base).continuousAt.tendsto
    change Tendsto W (nhds 0) (nhds (W 0)) at hWt0
    rw [hWzero] at hWt0
    exact hWt0
  rw [tendsto_subtype_rng]
  change Tendsto (fun p ↦ W p - base) (nhds 0) (nhds (0 : Fin 6 → ℝ))
  have hconst : Tendsto (fun _ : SixNodePositiveQuadraticGcdAxisParameter ↦ base)
      (nhds 0) (nhds base) := tendsto_const_nhds
  simpa only [sub_self] using hWt.sub hconst

theorem eventually_positiveSameFreeKCurve_coordinates
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      sixNodePositivePKCoordinateMap lam base
          (d.positiveSameFreeKCurve hlam hbaseSum p) =
        d.positiveCrossedKStateMap
          (((p.2, 0), 0), ![p.1.1, p.1.2]) := by
  have hactual := d.eventually_positiveSameFreeKWeight_actual
    hlam hbasePos hbaseSum hbaseFixed hPzero hQzero
  have hcrossZero : d.crossedIncomingCubic 0 =
      sixNodeCanonicalCubic lam base := by
    rw [d.crossedIncomingCubic_zero, ← d.sameLeft_zero]
    exact hPzero
  filter_upwards [hactual] with p hp
  apply Prod.ext
  · funext j
    change (sixNodeCanonicalCubic lam
          (sixNodeProbabilityAffineChart base
            (d.positiveSameFreeKCurve hlam hbaseSum p))).coeff (j : ℕ) -
        (sixNodeCanonicalCubic lam base).coeff (j : ℕ) =
      (d.crossedIncomingCubic ((p.2, 0), 0)).coeff (j : ℕ) -
        (d.crossedIncomingCubic 0).coeff (j : ℕ)
    rw [d.sixNodeProbabilityAffineChart_positiveSameFreeKCurve,
      hp.1, d.crossedIncomingCubic_same_axis, hcrossZero]
  · funext j
    change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeProbabilityAffineChart base
            (d.positiveSameFreeKCurve hlam hbaseSum p))).coeff (j : ℕ) -
        (sixNodeExplicitRecoveredQuadratic lam base).coeff (j : ℕ) =
      (![p.1.1, p.1.2] : Fin 2 → ℝ) j
    rw [d.sixNodeProbabilityAffineChart_positiveSameFreeKCurve, hp.2.1,
      sixNodePositiveFreeRecoveredQuadratic_coeff]
    fin_cases j <;> simp

theorem eventually_positiveHorizontalPreInverse_sameAxis_eq_curve
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      d.positiveHorizontalPreInverse hlam hbasePos hbaseSum hbaseFixed
          ((p, 0), 0) = d.positiveSameFreeKCurve hlam hbaseSum p := by
  have hcoord := d.eventually_positiveSameFreeKCurve_coordinates
    hlam hbasePos hbaseSum hbaseFixed hPzero hQzero
  have hcurveT := d.tendsto_positiveSameFreeKCurve
    hlam hbasePos hbaseSum hbaseFixed hQzero
  have hinv := hcurveT.eventually
    (eventually_sixNodePositivePKCoordinateInverse_map
      hlam hbasePos hbaseSum hbaseFixed)
  filter_upwards [hcoord, hinv] with p hp hinv
  change sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
      hlam hbasePos hbaseSum hbaseFixed
        (d.positiveCrossedKStateMap
          (((p.2, 0), 0), ![p.1.1, p.1.2])) =
    d.positiveSameFreeKCurve hlam hbaseSum p
  rw [← hp]
  exact hinv

theorem eventually_positiveHorizontalPreInverse_sameAxis_normals_zero
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      sixNodePositiveTangentCurrentLowerNormal lam base
          (d.positiveHorizontalPreInverse
            hlam hbasePos hbaseSum hbaseFixed ((p, 0), 0)) = 0 ∧
        sixNodePositiveTangentCurrentUpperNormal lam base
          (d.positiveHorizontalPreInverse
            hlam hbasePos hbaseSum hbaseFixed ((p, 0), 0)) = 0 := by
  have heq := d.eventually_positiveHorizontalPreInverse_sameAxis_eq_curve
    hlam hbasePos hbaseSum hbaseFixed hPzero hQzero
  have hactual := d.eventually_positiveSameFreeKWeight_actual
    hlam hbasePos hbaseSum hbaseFixed hPzero hQzero
  filter_upwards [heq, hactual] with p heq hp
  rw [heq]
  have hnormal : sixNodeExplicitFactorNormal lam
      (sixNodeProbabilityAffineChart base
        (d.positiveSameFreeKCurve hlam hbaseSum p)) = 0 := by
    rw [d.sixNodeProbabilityAffineChart_positiveSameFreeKCurve]
    exact hp.2.2
  have hnormal' : sixNodeExplicitFactorNormal lam
      (d.positiveSameFreeKWeight lam base p) = 0 := by
    simpa only [d.sixNodeProbabilityAffineChart_positiveSameFreeKCurve] using hnormal
  constructor <;>
    simp [sixNodePositiveTangentCurrentLowerNormal,
      sixNodePositiveTangentCurrentUpperNormal,
      sixNodeCleanFactorCoordinateCurrentLowerNormal,
      sixNodeCleanFactorCoordinateCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients, hnormal']

noncomputable def positiveMixedFreeKCurve
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (p : SixNodePositiveQuadraticGcdAxisParameter) :
    SixNodeProbabilityTangent :=
  sixNodeProbabilityTangentOfWeight base
    (d.positiveMixedFreeKWeight lam base p) hbaseSum
    (sum_sixNodeFixedFactorWeight_eq_one hlam
      (sixNodePositiveFreeRecoveredQuadratic_isMonicOfDegree
        lam base ![p.1.1, p.1.2])
      (sixNodeQuadraticGcdMixedRight_isMonicOfDegree (d.root p.2)))

@[simp] theorem sixNodeProbabilityAffineChart_positiveMixedFreeKCurve
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (p : SixNodePositiveQuadraticGcdAxisParameter) :
    sixNodeProbabilityAffineChart base
      (d.positiveMixedFreeKCurve hlam hbaseSum p) =
        d.positiveMixedFreeKWeight lam base p := by
  exact sixNodeProbabilityAffineChart_tangentOfWeight _ _ _ _

theorem tendsto_positiveMixedFreeKCurve
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    Tendsto (d.positiveMixedFreeKCurve hlam hbaseSum) (nhds 0) (nhds 0) := by
  let W := d.positiveMixedFreeKWeight lam base
  have hKbase : (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hbasePos
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbasePos
  have henergy :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hbasePos).ne'
  have hQzeroMixed : sixNodeQuadraticGcdMixedRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [d.mixedRight_zero, ← d.sameRight_zero]
    exact hQzero
  have hWzero : W 0 = base := by
    change sixNodeFixedFactorWeight lam
      (sixNodePositiveFreeRecoveredQuadratic lam base 0)
      (sixNodeQuadraticGcdMixedRight (d.root 0)) = base
    rw [sixNodePositiveFreeRecoveredQuadratic_zero hKbase, hQzeroMixed]
    exact sixNodeFixedFactorWeight_explicit_eq_of_regular
      hlam hdet henergy hbaseFixed
  have hWt : Tendsto W (nhds 0) (nhds base) := by
    have hWt0 :=
      (d.positiveMixedFreeKWeight_contDiffAt lam base).continuousAt.tendsto
    change Tendsto W (nhds 0) (nhds (W 0)) at hWt0
    rw [hWzero] at hWt0
    exact hWt0
  rw [tendsto_subtype_rng]
  change Tendsto (fun p ↦ W p - base) (nhds 0) (nhds (0 : Fin 6 → ℝ))
  have hconst : Tendsto (fun _ : SixNodePositiveQuadraticGcdAxisParameter ↦ base)
      (nhds 0) (nhds base) := tendsto_const_nhds
  simpa only [sub_self] using hWt.sub hconst

theorem eventually_positiveMixedFreeKCurve_coordinates
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      sixNodePositivePKCoordinateMap lam base
          (d.positiveMixedFreeKCurve hlam hbaseSum p) =
        d.positiveCrossedKStateMap
          (((0, p.2), 0), ![p.1.1, p.1.2]) := by
  have hactual := d.eventually_positiveMixedFreeKWeight_actual
    hlam hbasePos hbaseSum hbaseFixed hPzero hQzero
  have hcrossZero : d.crossedIncomingCubic 0 =
      sixNodeCanonicalCubic lam base := by
    rw [d.crossedIncomingCubic_zero, ← d.sameLeft_zero]
    exact hPzero
  filter_upwards [hactual] with p hp
  apply Prod.ext
  · funext j
    change (sixNodeCanonicalCubic lam
          (sixNodeProbabilityAffineChart base
            (d.positiveMixedFreeKCurve hlam hbaseSum p))).coeff (j : ℕ) -
        (sixNodeCanonicalCubic lam base).coeff (j : ℕ) =
      (d.crossedIncomingCubic ((0, p.2), 0)).coeff (j : ℕ) -
        (d.crossedIncomingCubic 0).coeff (j : ℕ)
    rw [d.sixNodeProbabilityAffineChart_positiveMixedFreeKCurve,
      hp.1, d.crossedIncomingCubic_mixed_axis, hcrossZero]
  · funext j
    change (sixNodeExplicitRecoveredQuadratic lam
          (sixNodeProbabilityAffineChart base
            (d.positiveMixedFreeKCurve hlam hbaseSum p))).coeff (j : ℕ) -
        (sixNodeExplicitRecoveredQuadratic lam base).coeff (j : ℕ) =
      (![p.1.1, p.1.2] : Fin 2 → ℝ) j
    rw [d.sixNodeProbabilityAffineChart_positiveMixedFreeKCurve, hp.2.1,
      sixNodePositiveFreeRecoveredQuadratic_coeff]
    fin_cases j <;> simp

theorem eventually_positiveHorizontalPreInverse_mixedAxis_eq_curve
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      d.positiveHorizontalPreInverse hlam hbasePos hbaseSum hbaseFixed
          (((p.1, 0), p.2), 0) = d.positiveMixedFreeKCurve hlam hbaseSum p := by
  have hcoord := d.eventually_positiveMixedFreeKCurve_coordinates
    hlam hbasePos hbaseSum hbaseFixed hPzero hQzero
  have hcurveT := d.tendsto_positiveMixedFreeKCurve
    hlam hbasePos hbaseSum hbaseFixed hQzero
  have hinv := hcurveT.eventually
    (eventually_sixNodePositivePKCoordinateInverse_map
      hlam hbasePos hbaseSum hbaseFixed)
  filter_upwards [hcoord, hinv] with p hp hinv
  change sixNodePositivePKCoordinateInverse_of_positive_fixedSheet
      hlam hbasePos hbaseSum hbaseFixed
        (d.positiveCrossedKStateMap
          (((0, p.2), 0), ![p.1.1, p.1.2])) =
    d.positiveMixedFreeKCurve hlam hbaseSum p
  rw [← hp]
  exact hinv

theorem eventually_positiveHorizontalPreInverse_mixedAxis_normals_zero
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hbasePos : ∀ i, 0 < base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      sixNodePositiveTangentCurrentLowerNormal lam base
          (d.positiveHorizontalPreInverse hlam hbasePos hbaseSum hbaseFixed
            (((p.1, 0), p.2), 0)) = 0 ∧
        sixNodePositiveTangentCurrentUpperNormal lam base
          (d.positiveHorizontalPreInverse hlam hbasePos hbaseSum hbaseFixed
            (((p.1, 0), p.2), 0)) = 0 := by
  have heq := d.eventually_positiveHorizontalPreInverse_mixedAxis_eq_curve
    hlam hbasePos hbaseSum hbaseFixed hPzero hQzero
  have hactual := d.eventually_positiveMixedFreeKWeight_actual
    hlam hbasePos hbaseSum hbaseFixed hPzero hQzero
  filter_upwards [heq, hactual] with p heq hp
  rw [heq]
  have hnormal : sixNodeExplicitFactorNormal lam
      (sixNodeProbabilityAffineChart base
        (d.positiveMixedFreeKCurve hlam hbaseSum p)) = 0 := by
    rw [d.sixNodeProbabilityAffineChart_positiveMixedFreeKCurve]
    exact hp.2.2
  have hnormal' : sixNodeExplicitFactorNormal lam
      (d.positiveMixedFreeKWeight lam base p) = 0 := by
    simpa only [d.sixNodeProbabilityAffineChart_positiveMixedFreeKCurve] using hnormal
  constructor <;>
    simp [sixNodePositiveTangentCurrentLowerNormal,
      sixNodePositiveTangentCurrentUpperNormal,
      sixNodeCleanFactorCoordinateCurrentLowerNormal,
      sixNodeCleanFactorCoordinateCurrentUpperNormal,
      sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients, hnormal']

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
