module

public import ProofProject.SixNodeQuadraticGcdAllocationBranches

@[expose] public section


/-!
# Positive fixed-quadratic allocation through a quadratic-gcd collision

At an all-positive proper quadratic-gcd collision the recovered quadratic
may be kept fixed.  Splitting both common cubic roots and taking the same
allocation produces an analytic family of actual positive fixed-sheet
weights.  Away from the collision the allocated cubics are coprime, while
at the collision the family returns to the prescribed weight.

This is the positive-support counterpart of the endpoint allocation already
contained in `SixNodeQuadraticGcdAllocationBranches`.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 4000000

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- Keep the recovered quadratic of the positive collision point fixed and
use the right same-allocation cubic as the complementary cubic. -/
def positiveFixedFactorWeight
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (q : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (sixNodeExplicitRecoveredQuadratic lam base)
    (sixNodeQuadraticGcdSameRight (d.root q))

/-- The swapped weight on the same fixed quadratic. -/
def positiveFixedFactorWeightSwap
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (q : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (sixNodeExplicitRecoveredQuadratic lam base)
    (sixNodeQuadraticGcdSameLeft (d.root q))

theorem positiveFixedFactorWeight_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) :
    AnalyticAt ℝ (d.positiveFixedFactorWeight lam base) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun q ↦
    sixNodeNodalWeight lam i *
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam i) *
        (sixNodeQuadraticGcdSameRight (d.root q)).eval (lam i)) 0
  exact (analyticAt_const.mul analyticAt_const).mul
    (d.sameRight_eval_analyticAt (lam i))

theorem positiveFixedFactorWeightSwap_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) :
    AnalyticAt ℝ (d.positiveFixedFactorWeightSwap lam base) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun q ↦
    sixNodeNodalWeight lam i *
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam i) *
        (sixNodeQuadraticGcdSameLeft (d.root q)).eval (lam i)) 0
  exact (analyticAt_const.mul analyticAt_const).mul
    (d.sameLeft_eval_analyticAt (lam i))

theorem positiveFixedFactorWeight_zero_of_regular
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base))
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.positiveFixedFactorWeight lam base 0 = base := by
  rw [positiveFixedFactorWeight, hQzero]
  exact sixNodeFixedFactorWeight_explicit_eq_of_regular
    hlam hdet henergy hfixed

/-- The complete actual-data package for the positive fixed-quadratic same
allocation through a quadratic-gcd collision. -/
structure SixNodePositiveQuadraticGcdFixedFactorActualData
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam base : Fin 6 → ℝ) (q : ℝ) : Prop where
  weight_sum : ∑ i : Fin 6, d.positiveFixedFactorWeight lam base q i = 1
  weight_pos : ∀ i, 0 < d.positiveFixedFactorWeight lam base q i
  swap_weight_sum :
    ∑ i : Fin 6, d.positiveFixedFactorWeightSwap lam base q i = 1
  swap_weight_pos : ∀ i, 0 < d.positiveFixedFactorWeightSwap lam base q i
  canonical_current :
    sixNodeCanonicalCubic lam (d.positiveFixedFactorWeight lam base q) =
      sixNodeQuadraticGcdSameLeft (d.root q)
  canonical_swap :
    sixNodeCanonicalCubic lam
        (d.positiveFixedFactorWeightSwap lam base q) =
      sixNodeQuadraticGcdSameRight (d.root q)
  energy_current :
    threeStepWeightEnergy lam (d.positiveFixedFactorWeight lam base q) =
      C₀ - q ^ 2
  energy_swap :
    threeStepWeightEnergy lam
        (d.positiveFixedFactorWeightSwap lam base q) = C₀ - q ^ 2
  weight_map :
    threeStepWeightMap lam (d.positiveFixedFactorWeight lam base q) =
      d.positiveFixedFactorWeightSwap lam base q
  recovered_current :
    sixNodeExplicitRecoveredQuadratic lam
        (d.positiveFixedFactorWeight lam base q) =
      sixNodeExplicitRecoveredQuadratic lam base
  recovered_swap :
    sixNodeExplicitRecoveredQuadratic lam
        (d.positiveFixedFactorWeightSwap lam base q) =
      sixNodeExplicitRecoveredQuadratic lam base
  normal_zero :
    sixNodeExplicitFactorNormal lam
      (d.positiveFixedFactorWeight lam base q) = 0
  fixed_sheet :
    sixNodeCanonicalCubic lam (d.positiveFixedFactorWeight lam base q) *
        sixNodeCanonicalCubic lam
          (threeStepWeightMap lam
            (d.positiveFixedFactorWeight lam base q)) =
      sixNodeNodalPolynomial lam +
        C (threeStepWeightEnergy lam
          (d.positiveFixedFactorWeight lam base q))
  coprime_of_ne : q ≠ 0 →
    IsCoprime
      (sixNodeCanonicalCubic lam
        (d.positiveFixedFactorWeight lam base q))
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam
          (d.positiveFixedFactorWeight lam base q)))

/-- A proper positive quadratic-gcd collision is the limit of actual positive
coprime points on the same recovered-quadratic sheet. -/
theorem eventually_positiveFixedFactorActualData
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (hbase : ∀ i, 0 < base i)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ q in nhds 0,
      SixNodePositiveQuadraticGcdFixedFactorActualData d lam base q := by
  let W : ℝ → Fin 6 → ℝ := d.positiveFixedFactorWeight lam base
  let W₁ : ℝ → Fin 6 → ℝ := d.positiveFixedFactorWeightSwap lam base
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbase
  have henergyPos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hbase
  have henergy : threeStepWeightEnergy lam base ≠ 0 := henergyPos.ne'
  have hnextPos :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hbase hfixed
  have hdetNext :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos
  have hKmono :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hbase
  have hWanalytic : AnalyticAt ℝ W 0 := by
    simpa only [W] using d.positiveFixedFactorWeight_analyticAt lam base
  have hWzero : W 0 = base := by
    exact d.positiveFixedFactorWeight_zero_of_regular
      hlam hdet henergy hfixed hQzero
  have hW₁analytic : AnalyticAt ℝ W₁ 0 := by
    simpa only [W₁] using d.positiveFixedFactorWeightSwap_analyticAt lam base
  have hfixedZero : sixNodeQuadraticGcdSameLeft (d.root 0) *
        sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeNodalPolynomial lam +
        C (threeStepWeightEnergy lam base) := by
    rw [hPzero, hQzero]
    exact hfixed
  have hdetWzero : (finiteMomentGram 3 lam (W 0)).det ≠ 0 := by
    rw [hWzero]
    exact hdet
  have hmapZeroRaw := threeStepWeightMap_fixedFactorWeight
    hlam (sixNodeQuadraticGcdSameLeft_isMonicOfDegree (d.root 0))
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root 0))
      hKmono henergy hfixedZero (by
        simpa only [W, positiveFixedFactorWeight] using hdetWzero)
  have hmapZero : threeStepWeightMap lam (W 0) = W₁ 0 := by
    simpa only [W, W₁, positiveFixedFactorWeight,
      positiveFixedFactorWeightSwap] using hmapZeroRaw
  have hW₁zero : W₁ 0 = threeStepWeightMap lam base := by
    rw [hWzero] at hmapZero
    exact hmapZero.symm
  have hWpos : ∀ᶠ q in nhds 0, ∀ i, 0 < W q i := by
    rw [Filter.eventually_all]
    intro i
    have hi := (continuousAt_apply i (W 0)).tendsto.comp
      hWanalytic.continuousAt.tendsto
    rw [hWzero] at hi
    simpa only [Function.comp_apply] using
      hi.eventually (eventually_gt_nhds (hbase i))
  have hW₁pos : ∀ᶠ q in nhds 0, ∀ i, 0 < W₁ q i := by
    rw [Filter.eventually_all]
    intro i
    have hi := (continuousAt_apply i (W₁ 0)).tendsto.comp
      hW₁analytic.continuousAt.tendsto
    rw [hW₁zero] at hi
    simpa only [Function.comp_apply] using
      hi.eventually (eventually_gt_nhds (hnextPos i))
  have henergyEvent : ∀ᶠ q in nhds 0,
      threeStepWeightEnergy lam base - q ^ 2 ≠ 0 := by
    have hc : ContinuousAt
        (fun _ : ℝ ↦ threeStepWeightEnergy lam base) 0 := continuousAt_const
    have hq : ContinuousAt (fun q : ℝ ↦ q ^ 2) 0 :=
      continuousAt_id.pow 2
    have ht := (hc.sub hq).tendsto
    have hev := ht.eventually
      (eventually_ne_nhds (sub_ne_zero.mpr (by simpa using henergy)))
    simpa only [Pi.sub_apply] using hev
  have hfixedEvent : ∀ᶠ q in nhds 0,
      sixNodeQuadraticGcdSameLeft (d.root q) *
          sixNodeQuadraticGcdSameRight (d.root q) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base - q ^ 2) := by
    filter_upwards [d.eventually_allocations_fixedProduct] with q hq
    exact hq.1
  have hcoprimeEvent : ∀ᶠ q in nhds 0, q ≠ 0 →
      IsCoprime (sixNodeQuadraticGcdSameLeft (d.root q))
        (sixNodeQuadraticGcdSameRight (d.root q)) := by
    filter_upwards [d.eventually_allocations_coprime_of_ne] with q hq hq0
    exact (hq hq0).1
  filter_upwards [hWpos, hW₁pos, henergyEvent, hfixedEvent,
    hcoprimeEvent] with q hWposq hW₁posq hCq hfixedq hcoprimeq
  have hdetq : (finiteMomentGram 3 lam (W q)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hWposq
  have hdetSwapq : (finiteMomentGram 3 lam (W₁ q)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hW₁posq
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (sixNodeQuadraticGcdSameLeft_isMonicOfDegree (d.root q))
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root q))
      hKmono hCq hfixedq
      (by simpa only [W, positiveFixedFactorWeight] using hdetq)
      (by simpa only [W₁, positiveFixedFactorWeightSwap] using hdetSwapq)
  rcases hactual with ⟨hsum, hsumSwap, hcanonical, hcanonicalSwap,
    henergyEq, henergySwapEq, hmap, hKactual, hKactualSwap,
    hnormal⟩
  change ∑ i : Fin 6, W q i = 1 at hsum
  change ∑ i : Fin 6, W₁ q i = 1 at hsumSwap
  change sixNodeCanonicalCubic lam (W q) =
    sixNodeQuadraticGcdSameLeft (d.root q) at hcanonical
  change sixNodeCanonicalCubic lam (W₁ q) =
    sixNodeQuadraticGcdSameRight (d.root q) at hcanonicalSwap
  change threeStepWeightEnergy lam (W q) =
    threeStepWeightEnergy lam base - q ^ 2 at henergyEq
  change threeStepWeightEnergy lam (W₁ q) =
    threeStepWeightEnergy lam base - q ^ 2 at henergySwapEq
  change threeStepWeightMap lam (W q) = W₁ q at hmap
  change sixNodeExplicitRecoveredQuadratic lam (W q) =
    sixNodeExplicitRecoveredQuadratic lam base at hKactual
  change sixNodeExplicitRecoveredQuadratic lam (W₁ q) =
    sixNodeExplicitRecoveredQuadratic lam base at hKactualSwap
  change sixNodeExplicitFactorNormal lam (W q) = 0 at hnormal
  have hfixedActual : sixNodeCanonicalCubic lam (W q) *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam (W q)) =
      sixNodeNodalPolynomial lam +
        C (threeStepWeightEnergy lam (W q)) := by
    rw [hcanonical, hmap, hcanonicalSwap, henergyEq]
    exact hfixedq
  refine {
    weight_sum := ?_
    weight_pos := ?_
    swap_weight_sum := ?_
    swap_weight_pos := ?_
    canonical_current := ?_
    canonical_swap := ?_
    energy_current := ?_
    energy_swap := ?_
    weight_map := ?_
    recovered_current := ?_
    recovered_swap := ?_
    normal_zero := ?_
    fixed_sheet := ?_
    coprime_of_ne := ?_ }
  · simpa only [W] using hsum
  · simpa only [W] using hWposq
  · simpa only [W₁] using hsumSwap
  · simpa only [W₁] using hW₁posq
  · simpa only [W] using hcanonical
  · simpa only [W₁] using hcanonicalSwap
  · simpa only [W] using henergyEq
  · simpa only [W₁] using henergySwapEq
  · simpa only [W, W₁] using hmap
  · simpa only [W] using hKactual
  · simpa only [W₁] using hKactualSwap
  · simpa only [W] using hnormal
  · simpa only [W] using hfixedActual
  · intro hq0
    rw [show sixNodeCanonicalCubic lam
          (d.positiveFixedFactorWeight lam base q) =
        sixNodeQuadraticGcdSameLeft (d.root q) by
          simpa only [W] using hcanonical,
      show threeStepWeightMap lam
          (d.positiveFixedFactorWeight lam base q) = W₁ q by
          simpa only [W] using hmap,
      show sixNodeCanonicalCubic lam (W₁ q) =
          sixNodeQuadraticGcdSameRight (d.root q) by exact hcanonicalSwap]
    exact hcoprimeq hq0

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
