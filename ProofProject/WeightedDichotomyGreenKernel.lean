module

public import ProofProject.DiscreteDichotomyGreenRecurrence

@[expose] public section


/-!
# Weighted Green kernels from a discrete dichotomy

This file connects the exact two-sided recurrence with the bounded-sequence
Green operator.  The input sequence stores a normalized forcing, `scale`
restores its decay, and `weight` stores the growing error weight.  Analytic
estimates enter only through summability and a uniform row bound.
-/

namespace ProofProject

noncomputable section

open scoped BoundedContinuousFunction BigOperators

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "BSeq" => BoundedContinuousFunction ℕ

/-- Stable row operator after inserting the forcing decay and the output
error weight. -/
def weightedDichotomyStableRow
    (D : DiscreteDichotomyEvolution E) (weight scale : ℕ → ℝ)
    (n k : ℕ) : BSeq E →L[ℝ] E :=
  (weight n * scale k) •
    (D.stable n k).comp (BoundedContinuousFunction.evalCLM ℝ k)

/-- Terminal row operator after inserting the forcing decay and the output
error weight.  The second natural-number argument enumerates the tail. -/
def weightedDichotomyTerminalRow
    (D : DiscreteDichotomyEvolution E) (weight scale : ℕ → ℝ)
    (n j : ℕ) : BSeq E →L[ℝ] E :=
  (weight n * scale (n + j)) •
    (D.terminal n (n + j)).comp
      (BoundedContinuousFunction.evalCLM ℝ (n + j))

@[simp]
theorem weightedDichotomyStableRow_apply
    (D : DiscreteDichotomyEvolution E) (weight scale : ℕ → ℝ)
    (n k : ℕ) (x : BSeq E) :
    weightedDichotomyStableRow D weight scale n k x =
      weight n • D.stable n k (scale k • x k) := by
  simp [weightedDichotomyStableRow, mul_smul]

@[simp]
theorem weightedDichotomyTerminalRow_apply
    (D : DiscreteDichotomyEvolution E) (weight scale : ℕ → ℝ)
    (n j : ℕ) (x : BSeq E) :
    weightedDichotomyTerminalRow D weight scale n j x =
      weight n •
        D.terminal n (n + j) (scale (n + j) • x (n + j)) := by
  simp [weightedDichotomyTerminalRow, mul_smul]

/-- The analytic estimates required to turn the weighted dichotomy rows into
a bounded operator.  Later specializations prove these from the explicit
critical spectrum and scalar convolution bounds. -/
structure WeightedDichotomyGreenEstimates
    (D : DiscreteDichotomyEvolution E) (weight scale : ℕ → ℝ) where
  bound : NNReal
  terminal_summable_norm : ∀ n, Summable
    (fun j ↦ ‖weightedDichotomyTerminalRow D weight scale n j‖)
  row_norm_bound : ∀ n,
    (∑ k ∈ Finset.range n,
        ‖weightedDichotomyStableRow D weight scale n k‖) +
      (∑' j, ‖weightedDichotomyTerminalRow D weight scale n j‖) ≤ bound

/-- The bounded-sequence Green kernel associated with weighted dichotomy
estimates. -/
def WeightedDichotomyGreenEstimates.kernel
    {D : DiscreteDichotomyEvolution E} {weight scale : ℕ → ℝ}
    (est : WeightedDichotomyGreenEstimates D weight scale) :
    TwoSidedSequenceGreenKernel E where
  stable := weightedDichotomyStableRow D weight scale
  terminal := weightedDichotomyTerminalRow D weight scale
  bound := est.bound
  terminal_summable_norm := est.terminal_summable_norm
  row_norm_bound := est.row_norm_bound

/-- Pointwise forcing restored from its normalized bounded-sequence form. -/
def weightedDichotomyForcing
    (scale : ℕ → ℝ) (x : BSeq E) : ℕ → E :=
  fun n ↦ scale n • x n

/-- The weighted Green row is exactly the growing weight times the ordinary
dichotomy Green value of the restored forcing. -/
theorem WeightedDichotomyGreenEstimates.row_apply
    {D : DiscreteDichotomyEvolution E} {weight scale : ℕ → ℝ}
    (est : WeightedDichotomyGreenEstimates D weight scale)
    (x : BSeq E) (n : ℕ)
    (hsummable : Summable (fun j ↦
      D.terminal n (n + j) (scale (n + j) • x (n + j)))) :
    est.kernel.row n x =
      weight n • D.greenValue (weightedDichotomyForcing scale x) n := by
  rw [TwoSidedSequenceGreenKernel.row,
    DiscreteDichotomyEvolution.greenValue,
    DiscreteDichotomyEvolution.stableValue,
    DiscreteDichotomyEvolution.terminalValue]
  simp only [WeightedDichotomyGreenEstimates.kernel,
    weightedDichotomyForcing]
  rw [ContinuousLinearMap.sub_apply]
  have hfinite :
      (∑ k ∈ Finset.range n,
          weightedDichotomyStableRow D weight scale n k) x =
        ∑ k ∈ Finset.range n,
          weightedDichotomyStableRow D weight scale n k x := by
    simp
  have hinfinite :
      (∑' j, weightedDichotomyTerminalRow D weight scale n j) x =
        ∑' j, weightedDichotomyTerminalRow D weight scale n j x := by
    simpa only [WeightedDichotomyGreenEstimates.kernel,
      ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ E x).map_tsum
        (est.kernel.summable_terminal n)
  rw [hfinite, hinfinite, smul_sub, Finset.smul_sum,
    ← hsummable.tsum_const_smul (weight n)]
  simp only [weightedDichotomyStableRow_apply,
    weightedDichotomyTerminalRow_apply]

/-- Operator form of `row_apply`. -/
theorem WeightedDichotomyGreenEstimates.operator_apply
    {D : DiscreteDichotomyEvolution E} {weight scale : ℕ → ℝ}
    (est : WeightedDichotomyGreenEstimates D weight scale)
    (x : BSeq E) (n : ℕ)
    (hsummable : Summable (fun j ↦
      D.terminal n (n + j) (scale (n + j) • x (n + j)))) :
    est.kernel.operator x n =
      weight n • D.greenValue (weightedDichotomyForcing scale x) n := by
  rw [TwoSidedSequenceGreenKernel.operator_apply]
  exact est.row_apply x n hsummable

/-- After cancelling the nonzero output weights, the weighted Green operator
solves the original inhomogeneous recurrence exactly. -/
theorem WeightedDichotomyGreenEstimates.unscaled_operator_succ
    {D : DiscreteDichotomyEvolution E} {weight scale : ℕ → ℝ}
    (est : WeightedDichotomyGreenEstimates D weight scale)
    (hweight : ∀ n, weight n ≠ 0)
    (x : BSeq E)
    (hsummable : ∀ m, Summable (fun j ↦
      D.terminal m (m + j) (scale (m + j) • x (m + j))))
    (n : ℕ) :
    (weight (n + 1))⁻¹ • est.kernel.operator x (n + 1) =
      D.step n ((weight n)⁻¹ • est.kernel.operator x n) +
        scale n • x n := by
  rw [est.operator_apply x (n + 1) (hsummable (n + 1)),
    est.operator_apply x n (hsummable n)]
  rw [inv_smul_smul₀ (hweight (n + 1)), inv_smul_smul₀ (hweight n)]
  exact D.greenValue_succ (weightedDichotomyForcing scale x) n hsummable

/-- Absolute convergence of every terminal tail after evaluation on a bounded
normalized forcing sequence. Thus terminal summability is already contained
in the operator-row hypotheses; nonlinear applications do not need
to establish it again. -/
theorem WeightedDichotomyGreenEstimates.terminal_summable_apply
    {D : DiscreteDichotomyEvolution E} {weight scale : ℕ → ℝ}
    (est : WeightedDichotomyGreenEstimates D weight scale)
    (hweight : ∀ n, weight n ≠ 0)
    (x : BSeq E) (n : ℕ) :
    Summable (fun j ↦
      D.terminal n (n + j) (scale (n + j) • x (n + j))) := by
  have hmajor : Summable (fun j ↦
      ‖weightedDichotomyTerminalRow D weight scale n j‖ * ‖x‖) :=
    (est.terminal_summable_norm n).mul_right ‖x‖
  have hevaluated : Summable (fun j ↦
      weightedDichotomyTerminalRow D weight scale n j x) := by
    apply Summable.of_norm
    exact hmajor.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _)
      (fun j ↦ (weightedDichotomyTerminalRow D weight scale n j).le_opNorm x)
  have hunscaled := hevaluated.const_smul (weight n)⁻¹
  simpa only [weightedDichotomyTerminalRow_apply,
    inv_smul_smul₀ (hweight n)] using hunscaled

/-- Weighted dichotomy shadow theorem. Once the row estimates,
local nonlinear estimates, and tail summability are supplied, Banach's
theorem produces a vanishing exact solution of the nonlinear recurrence. -/
theorem exists_tendsto_zero_orbit_of_weightedDichotomyGreen
    {D : DiscreteDichotomyEvolution E} {weight scale : ℕ → ℝ}
    (est : WeightedDichotomyGreenEstimates D weight scale)
    (hweight_ne : ∀ n, weight n ≠ 0)
    (hweight : Filter.Tendsto weight Filter.atTop Filter.atTop)
    (radius bound : ℝ) (hradius : 0 ≤ radius)
    (hbound_nonneg : 0 ≤ bound)
    (f : ℕ → E → E)
    (hbound : ∀ n x, ‖x‖ ≤ radius → ‖f n x‖ ≤ bound)
    (L : NNReal)
    (hL : ∀ n x y, ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (f n x) (f n y) ≤ L * dist x y)
    (hself : ‖est.kernel.operator‖ * bound ≤ radius)
    (hcontract : ‖est.kernel.operator‖₊ * L < 1)
    (hsummable : ∀ (x : BSeq E), ‖x‖ ≤ radius → ∀ m,
      Summable (fun j ↦
        D.terminal m (m + j)
          (scale (m + j) • f (m + j) (x (m + j))))) :
    ∃ error : ℕ → E,
      Filter.Tendsto error Filter.atTop (nhds 0) ∧
        (∀ n, ‖weight n • error n‖ ≤ radius) ∧
        ∀ n, error (n + 1) =
          D.step n (error n) +
            scale n • f n (weight n • error n) := by
  obtain ⟨x, hx, hfix⟩ := exists_boundedSequenceGreenPicard_fixedPoint
    est.kernel.operator radius bound hradius hbound_nonneg f hbound L hL
      hself hcontract
  have hxnorm : ‖x‖ ≤ radius := mem_closedBall_zero_iff.mp hx
  let source := boundedSequenceSuperpositionOnBall
    radius bound f hbound x
  have hsource (m : ℕ) : source m = f m (x m) := by
    exact boundedSequenceSuperpositionOnBall_apply_of_norm_le
      radius bound f hbound hxnorm m
  have htail : ∀ m, Summable (fun j ↦
      D.terminal m (m + j) (scale (m + j) • source (m + j))) := by
    intro m
    simpa only [hsource] using hsummable x hxnorm m
  have hfixed : est.kernel.operator source = x := by
    simpa only [source, boundedSequenceGreenPicardMap] using hfix
  let error : ℕ → E := fun n ↦ (weight n)⁻¹ • x n
  refine ⟨error, boundedSequence_inv_smul_tendsto_zero x hweight, ?_, ?_⟩
  · intro n
    have hxpoint : ‖x n‖ ≤ radius := (x.norm_coe_le_norm n).trans hxnorm
    simpa only [error, smul_inv_smul₀ (hweight_ne n)] using hxpoint
  intro n
  have hrec := est.unscaled_operator_succ hweight_ne source htail n
  rw [hfixed] at hrec
  simpa only [error, hsource, smul_inv_smul₀ (hweight_ne n)] using hrec

/-- Weighted dichotomy shadow theorem with terminal convergence
discharged automatically from the retained row-norm estimates. -/
theorem exists_tendsto_zero_orbit_of_weightedDichotomyGreen'
    {D : DiscreteDichotomyEvolution E} {weight scale : ℕ → ℝ}
    (est : WeightedDichotomyGreenEstimates D weight scale)
    (hweight_ne : ∀ n, weight n ≠ 0)
    (hweight : Filter.Tendsto weight Filter.atTop Filter.atTop)
    (radius bound : ℝ) (hradius : 0 ≤ radius)
    (hbound_nonneg : 0 ≤ bound)
    (f : ℕ → E → E)
    (hbound : ∀ n x, ‖x‖ ≤ radius → ‖f n x‖ ≤ bound)
    (L : NNReal)
    (hL : ∀ n x y, ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      dist (f n x) (f n y) ≤ L * dist x y)
    (hself : ‖est.kernel.operator‖ * bound ≤ radius)
    (hcontract : ‖est.kernel.operator‖₊ * L < 1) :
    ∃ error : ℕ → E,
      Filter.Tendsto error Filter.atTop (nhds 0) ∧
        (∀ n, ‖weight n • error n‖ ≤ radius) ∧
        ∀ n, error (n + 1) =
          D.step n (error n) + scale n • f n (weight n • error n) := by
  apply exists_tendsto_zero_orbit_of_weightedDichotomyGreen
    est hweight_ne hweight radius bound hradius hbound_nonneg f hbound L hL
      hself hcontract
  intro x hx m
  let source := boundedSequenceSuperpositionOnBall radius bound f hbound x
  have hs := est.terminal_summable_apply hweight_ne source m
  simpa only [source,
    boundedSequenceSuperpositionOnBall_apply_of_norm_le
      radius bound f hbound hx] using hs

end

end ProofProject
