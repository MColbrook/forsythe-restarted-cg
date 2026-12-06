module

public import ProofProject.SixNodePositiveSelfDualRootKJet

@[expose] public section


/-!
# Positive fixed-quadratic allocation through a cubic-gcd collision

At an all-positive self-dual cubic-gcd collision the recovered quadratic may
be kept fixed. On the diagonal signed-Morse slice, allocate the three
positive branches to the current cubic and the three opposite branches to
the returned cubic. The resulting analytic weights are positive near the
base, lie on the fixed sheet, and have coprime cubic factors away from the
collision.

This is the explicit punctured-coprime branch used on the generic side of
the tied-ideal promotion.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- The even-labelled roots, one positive signed-Morse branch from each
double root. -/
def diagonalLeftCubic
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (q : ℝ) : Polynomial ℝ :=
  sixNodeQuadraticGcdSameLeft (d.root q)

/-- The odd-labelled roots, namely the three opposite signed-Morse
branches. -/
def diagonalRightCubic
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (q : ℝ) : Polynomial ℝ :=
  sixNodeQuadraticGcdSameRight (d.root q)

theorem diagonalLeftCubic_isMonicOfDegree
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (q : ℝ) :
    (d.diagonalLeftCubic q).IsMonicOfDegree 3 :=
  sixNodeQuadraticGcdSameLeft_isMonicOfDegree (d.root q)

theorem diagonalRightCubic_isMonicOfDegree
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (q : ℝ) :
    (d.diagonalRightCubic q).IsMonicOfDegree 3 :=
  sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root q)

/-- The diagonal left cubic is exactly the positive cubic in the three-root
chart. -/
theorem diagonalLeftCubic_eq_positiveCubic
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (q : ℝ) :
    d.diagonalLeftCubic q = d.positiveCubic (fun _ ↦ q) := by
  rfl

@[simp]
theorem diagonalLeftCubic_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    d.diagonalLeftCubic 0 =
      (X - C r₀) * (X - C r₁) * (X - C r₂) := by
  rw [d.diagonalLeftCubic_eq_positiveCubic]
  change d.positiveCubic 0 = _
  exact d.positiveCubic_zero

@[simp]
theorem diagonalRightCubic_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    d.diagonalRightCubic 0 =
      (X - C r₀) * (X - C r₁) * (X - C r₂) := by
  rw [diagonalRightCubic, d.root_zero]
  rfl

theorem diagonalLeftCubic_eval_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (x : ℝ) :
    AnalyticAt ℝ (fun q ↦ (d.diagonalLeftCubic q).eval x) 0 := by
  simp only [diagonalLeftCubic, sixNodeQuadraticGcdSameLeft,
    eval_mul, eval_sub, eval_X, eval_C]
  exact (((analyticAt_const.sub (d.root_analyticAt 0)).mul
    (analyticAt_const.sub (d.root_analyticAt 2))).mul
      (analyticAt_const.sub (d.root_analyticAt 4)))

theorem diagonalRightCubic_eval_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (x : ℝ) :
    AnalyticAt ℝ (fun q ↦ (d.diagonalRightCubic q).eval x) 0 := by
  simp only [diagonalRightCubic, sixNodeQuadraticGcdSameRight,
    eval_mul, eval_sub, eval_X, eval_C]
  exact (((analyticAt_const.sub (d.root_analyticAt 1)).mul
    (analyticAt_const.sub (d.root_analyticAt 3))).mul
      (analyticAt_const.sub (d.root_analyticAt 5)))

theorem eventually_diagonalCubics_fixedProduct
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    ∀ᶠ q in nhds 0,
      d.diagonalLeftCubic q * d.diagonalRightCubic q =
        D + C (C₀ - q ^ 2) := by
  filter_upwards [d.eventually_fixedProduct] with q hq
  calc
    d.diagonalLeftCubic q * d.diagonalRightCubic q =
        ∏ i : Fin 6, (X - C (d.root q i)) :=
      sixNodeQuadraticGcd_allocations_mul_eq (d.root q) |>.1
    _ = D + C (C₀ - q ^ 2) := hq.symm

theorem eventually_diagonalCubics_coprime_of_ne
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    ∀ᶠ q in nhds 0, q ≠ 0 →
      IsCoprime (d.diagonalLeftCubic q) (d.diagonalRightCubic q) := by
  filter_upwards [d.eventually_injective_of_ne] with q hq hq0
  exact (sixNodeQuadraticGcd_allocations_coprime_of_injective
    (hq hq0)).1

/-- Keep the recovered quadratic fixed and use the odd-labelled cubic as
the complementary factor. -/
def positiveFixedFactorWeight
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (q : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (sixNodeExplicitRecoveredQuadratic lam base)
    (d.diagonalRightCubic q)

/-- The swapped weight on the same fixed quadratic. -/
def positiveFixedFactorWeightSwap
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (q : ℝ) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (sixNodeExplicitRecoveredQuadratic lam base)
    (d.diagonalLeftCubic q)

theorem positiveFixedFactorWeight_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) :
    AnalyticAt ℝ (d.positiveFixedFactorWeight lam base) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun q ↦
    sixNodeNodalWeight lam i *
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam i) *
        (d.diagonalRightCubic q).eval (lam i)) 0
  exact (analyticAt_const.mul analyticAt_const).mul
    (d.diagonalRightCubic_eval_analyticAt (lam i))

theorem positiveFixedFactorWeightSwap_analyticAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) :
    AnalyticAt ℝ (d.positiveFixedFactorWeightSwap lam base) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun q ↦
    sixNodeNodalWeight lam i *
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam i) *
        (d.diagonalLeftCubic q).eval (lam i)) 0
  exact (analyticAt_const.mul analyticAt_const).mul
    (d.diagonalLeftCubic_eval_analyticAt (lam i))

theorem positiveFixedFactorWeight_zero_of_regular
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hQzero : d.diagonalRightCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.positiveFixedFactorWeight lam base 0 = base := by
  rw [positiveFixedFactorWeight, hQzero]
  exact sixNodeFixedFactorWeight_explicit_eq_of_regular
    hlam hdet henergy hfixed

/-- Actual positive fixed-sheet data on the diagonal cubic split. -/
structure SixNodePositiveCubicGcdFixedFactorActualData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (q : ℝ) : Prop where
  weight_sum : ∑ i : Fin 6, d.positiveFixedFactorWeight lam base q i = 1
  weight_pos : ∀ i, 0 < d.positiveFixedFactorWeight lam base q i
  swap_weight_sum :
    ∑ i : Fin 6, d.positiveFixedFactorWeightSwap lam base q i = 1
  swap_weight_pos : ∀ i, 0 < d.positiveFixedFactorWeightSwap lam base q i
  canonical_current :
    sixNodeCanonicalCubic lam (d.positiveFixedFactorWeight lam base q) =
      d.diagonalLeftCubic q
  canonical_swap :
    sixNodeCanonicalCubic lam
        (d.positiveFixedFactorWeightSwap lam base q) =
      d.diagonalRightCubic q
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

/-- A positive cubic-gcd collision is a limit of actual positive coprime
points on the fixed recovered-quadratic sheet. -/
theorem eventually_positiveFixedFactorActualData
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam)
    (hbase : ∀ i, 0 < base i)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.diagonalLeftCubic 0 =
      sixNodeCanonicalCubic lam base)
    (hQzero : d.diagonalRightCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ q in nhds 0,
      SixNodePositiveCubicGcdFixedFactorActualData d lam base q := by
  let W : ℝ → Fin 6 → ℝ := d.positiveFixedFactorWeight lam base
  let W₁ : ℝ → Fin 6 → ℝ := d.positiveFixedFactorWeightSwap lam base
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbase
  have henergyPos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hbase
  have henergy : threeStepWeightEnergy lam base ≠ 0 := henergyPos.ne'
  have hnextPos :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hbase hfixed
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
  have hfixedZero : d.diagonalLeftCubic 0 * d.diagonalRightCubic 0 =
      sixNodeNodalPolynomial lam +
        C (threeStepWeightEnergy lam base) := by
    rw [hPzero, hQzero]
    exact hfixed
  have hdetWzero : (finiteMomentGram 3 lam (W 0)).det ≠ 0 := by
    rw [hWzero]
    exact hdet
  have hmapZeroRaw := threeStepWeightMap_fixedFactorWeight
    hlam (d.diagonalLeftCubic_isMonicOfDegree 0)
      (d.diagonalRightCubic_isMonicOfDegree 0)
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
  have hfixedEvent := d.eventually_diagonalCubics_fixedProduct
  have hcoprimeEvent := d.eventually_diagonalCubics_coprime_of_ne
  filter_upwards [hWpos, hW₁pos, henergyEvent, hfixedEvent,
    hcoprimeEvent] with q hWposq hW₁posq hCq hfixedq hcoprimeq
  have hdetq : (finiteMomentGram 3 lam (W q)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hWposq
  have hdetSwapq : (finiteMomentGram 3 lam (W₁ q)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hW₁posq
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (d.diagonalLeftCubic_isMonicOfDegree q)
      (d.diagonalRightCubic_isMonicOfDegree q)
      hKmono hCq hfixedq
      (by simpa only [W, positiveFixedFactorWeight] using hdetq)
      (by simpa only [W₁, positiveFixedFactorWeightSwap] using hdetSwapq)
  rcases hactual with ⟨hsum, hsumSwap, hcanonical, hcanonicalSwap,
    henergyEq, henergySwapEq, hmap, hKactual, hKactualSwap,
    hnormal⟩
  change ∑ i : Fin 6, W q i = 1 at hsum
  change ∑ i : Fin 6, W₁ q i = 1 at hsumSwap
  change sixNodeCanonicalCubic lam (W q) =
    d.diagonalLeftCubic q at hcanonical
  change sixNodeCanonicalCubic lam (W₁ q) =
    d.diagonalRightCubic q at hcanonicalSwap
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
        d.diagonalLeftCubic q by
          simpa only [W] using hcanonical,
      show threeStepWeightMap lam
          (d.positiveFixedFactorWeight lam base q) = W₁ q by
          simpa only [W] using hmap,
      show sixNodeCanonicalCubic lam (W₁ q) =
          d.diagonalRightCubic q by exact hcanonicalSwap]
    exact hcoprimeq hq0

/-- On the diagonal signed-root slice with zero free-`K` displacement, the
local positive `(q,K)` weight chart is eventually exactly the explicit
fixed-quadratic allocation. -/
theorem eventually_positiveRootKWeightChart_diagonal_eq_fixedFactorWeight
    {lam base : Fin 6 → ℝ}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam)
    (hbase : ∀ i, 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.diagonalLeftCubic 0 =
      sixNodeCanonicalCubic lam base)
    (hQzero : d.diagonalRightCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ q in nhds 0,
      d.positiveRootKWeightChart hlam hbase hsum hfixed
          ((fun _ : Fin 3 ↦ q), (0 : Fin 2 → ℝ)) =
        d.positiveFixedFactorWeight lam base q := by
  let W : ℝ → Fin 6 → ℝ := d.positiveFixedFactorWeight lam base
  have hKmono :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_positive
      hlam hbase
  have hWSum (q : ℝ) : ∑ i : Fin 6, W q i = 1 := by
    exact sum_sixNodeFixedFactorWeight_eq_one hlam hKmono
      (d.diagonalRightCubic_isMonicOfDegree q)
  let z : ℝ → SixNodeProbabilityTangent := fun q ↦
    sixNodeProbabilityTangentBetween (W q) base (hWSum q) hsum
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbase
  have henergy :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hbase).ne'
  have hWanalytic : AnalyticAt ℝ W 0 := by
    simpa only [W] using d.positiveFixedFactorWeight_analyticAt lam base
  have hWzero : W 0 = base := by
    exact d.positiveFixedFactorWeight_zero_of_regular
      hlam hdet henergy hfixed hQzero
  have hzT : Tendsto z (nhds 0)
      (nhds (0 : SixNodeProbabilityTangent)) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun q ↦ W q - base) (nhds 0)
      (nhds (0 : Fin 6 → ℝ))
    have ht : Tendsto (fun q : ℝ ↦ W q - base) (nhds 0)
        (nhds (W 0 - base)) :=
      hWanalytic.continuousAt.tendsto.sub tendsto_const_nhds
    simpa only [hWzero, sub_self] using ht
  have hleft := eventually_sixNodePositivePKCoordinateInverse_map
    hlam hbase hsum hfixed
  have hleftAlong := hzT.eventually hleft
  have hactual := d.eventually_positiveFixedFactorActualData
    hlam hbase hfixed hPzero hQzero
  filter_upwards [hleftAlong, hactual] with q hleftq hdata
  have hchartW : sixNodeProbabilityAffineChart base (z q) = W q := by
    funext i
    simp only [sixNodeProbabilityAffineChart, z,
      sixNodeProbabilityTangentBetween, Pi.add_apply, Pi.sub_apply]
    ring
  let p : SixNodeCubicGcdPositiveRootKSource :=
    ((fun _ : Fin 3 ↦ q), (0 : Fin 2 → ℝ))
  have hpCubic : d.positiveCubic p.1 = d.diagonalLeftCubic q := by
    rfl
  have hpZero : d.positiveCubic 0 =
      sixNodeCanonicalCubic lam base := by
    exact (d.diagonalLeftCubic_eq_positiveCubic 0).symm.trans hPzero
  have hcoord : sixNodePositivePKCoordinateMap lam base (z q) =
      d.positiveRootKStateMap p := by
    apply Prod.ext
    · funext j
      change
        (sixNodeCanonicalCubic lam
              (sixNodeProbabilityAffineChart base (z q))).coeff (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ) =
          (d.positiveCubic p.1).coeff (j : ℕ) -
            (d.positiveCubic 0).coeff (j : ℕ)
      rw [hchartW]
      rw [show sixNodeCanonicalCubic lam (W q) =
          d.diagonalLeftCubic q by
        simpa only [W] using hdata.canonical_current]
      rw [hpCubic, hpZero]
    · funext j
      change
        (sixNodeExplicitRecoveredQuadratic lam
              (sixNodeProbabilityAffineChart base (z q))).coeff (j : ℕ) -
            (sixNodeExplicitRecoveredQuadratic lam base).coeff (j : ℕ) =
          p.2 j
      rw [hchartW]
      rw [show sixNodeExplicitRecoveredQuadratic lam (W q) =
          sixNodeExplicitRecoveredQuadratic lam base by
        simpa only [W] using hdata.recovered_current]
      simp [p]
  have htangent :
      d.positiveRootKProbabilityTangentChart hlam hbase hsum hfixed p =
        z q := by
    rw [positiveRootKProbabilityTangentChart, ← hcoord]
    exact hleftq
  rw [positiveRootKWeightChart]
  change sixNodeProbabilityAffineChart base
      (d.positiveRootKProbabilityTangentChart
        hlam hbase hsum hfixed p) = W q
  rw [htangent, hchartW]

/-- Every positive self-dual fixed sheet admits a diagonal analytic family
of actual positive coprime weights through it. -/
theorem exists_eventually_positiveFixedFactorActualData_of_selfDual
    {lam base : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (hbase : ∀ i, 0 < base i)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base)) :
    ∃ r₀ r₁ r₂ : ℝ,
      ∃ d : SixNodeCubicGcdSplitRootData
          (sixNodeNodalPolynomial lam)
            (threeStepWeightEnergy lam base) r₀ r₁ r₂,
        ∀ᶠ q in nhds 0,
          SixNodePositiveCubicGcdFixedFactorActualData d lam base q := by
  obtain ⟨r₀, _hr₀, r₁, _hr₁, r₂, _hr₂, d, hPzeroRaw⟩ :=
    exists_sixNodeCubicGcdSplitRootData_of_positiveSelfDualFixedSheet
      hord hbase hfixed hself hPsign
  have hPzero : d.diagonalLeftCubic 0 =
      sixNodeCanonicalCubic lam base := by
    rw [d.diagonalLeftCubic_eq_positiveCubic]
    change d.positiveCubic 0 = _
    exact hPzeroRaw
  have hQzero : d.diagonalRightCubic 0 =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [d.diagonalRightCubic_zero, hself]
    rw [d.positiveCubic_zero] at hPzeroRaw
    exact hPzeroRaw
  exact ⟨r₀, r₁, r₂, d,
    d.eventually_positiveFixedFactorActualData
      hord.injective hbase hfixed hPzero hQzero⟩

end SixNodeCubicGcdSplitRootData

end

end ProofProject
