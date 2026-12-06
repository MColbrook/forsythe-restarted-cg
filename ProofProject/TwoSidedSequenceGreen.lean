module

public import ProofProject.BoundedSequenceGreenContraction
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain

@[expose] public section


/-!
# A two-sided Green operator on bounded sequences

The harmonic shadow uses a forward sum on the stable summand and a terminal
sum on the centre/unstable summand.  This file constructs the resulting
bounded linear operator from row operators and a single uniform row-sum
estimate.  The algebraic evolution identities are intentionally left to the
spectral specialization; the convergence and operator-norm bookkeeping are
proved once here.
-/

namespace ProofProject

noncomputable section

open scoped BoundedContinuousFunction BigOperators

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation:max "BSeq " X:arg => (ℕ →ᵇ X)

/-- Row-operator data for a two-sided Green construction.  `stable n k` is
used only for `k < n`; `terminal n j` enumerates the infinite terminal tail.
The uniform row bound is stated at the operator level, so later spectral
modules can establish it by whatever explicit kernel estimates are most
convenient. -/
structure TwoSidedSequenceGreenKernel (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] where
  stable : ℕ → ℕ → (BSeq E →L[ℝ] E)
  terminal : ℕ → ℕ → (BSeq E →L[ℝ] E)
  bound : NNReal
  terminal_summable_norm : ∀ n, Summable (fun j ↦ ‖terminal n j‖)
  row_norm_bound : ∀ n,
    (∑ k ∈ Finset.range n, ‖stable n k‖) +
        (∑' j, ‖terminal n j‖) ≤ bound

/-- The `n`-th Green row: finite stable history minus the infinite terminal
tail. -/
def TwoSidedSequenceGreenKernel.row
    (K : TwoSidedSequenceGreenKernel E) (n : ℕ) : BSeq E →L[ℝ] E :=
  (∑ k ∈ Finset.range n, K.stable n k) - ∑' j, K.terminal n j

/-- Absolute convergence of the terminal row in the Banach space of bounded
linear maps. -/
theorem TwoSidedSequenceGreenKernel.summable_terminal
    (K : TwoSidedSequenceGreenKernel E) (n : ℕ) :
    Summable (K.terminal n) :=
  (K.terminal_summable_norm n).of_norm

/-- Each Green row has operator norm bounded by the common row-sum constant. -/
theorem TwoSidedSequenceGreenKernel.norm_row_le
    (K : TwoSidedSequenceGreenKernel E) (n : ℕ) :
    ‖K.row n‖ ≤ K.bound := by
  calc
    ‖K.row n‖ ≤
        ‖∑ k ∈ Finset.range n, K.stable n k‖ +
          ‖∑' j, K.terminal n j‖ := by
      exact norm_sub_le _ _
    _ ≤ (∑ k ∈ Finset.range n, ‖K.stable n k‖) +
          (∑' j, ‖K.terminal n j‖) := by
      gcongr
      · exact norm_sum_le _ _
      · exact norm_tsum_le_tsum_norm (K.terminal_summable_norm n)
    _ ≤ K.bound := K.row_norm_bound n

/-- Pointwise action of all Green rows, as a bounded sequence. -/
def TwoSidedSequenceGreenKernel.toBoundedSequence
    (K : TwoSidedSequenceGreenKernel E) (x : BSeq E) : BSeq E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n ↦ K.row n x) (K.bound * ‖x‖) (fun n ↦ by
      exact (K.row n).le_opNorm x |>.trans <|
        mul_le_mul_of_nonneg_right (K.norm_row_le n) (norm_nonneg x))

@[simp]
theorem TwoSidedSequenceGreenKernel.toBoundedSequence_apply
    (K : TwoSidedSequenceGreenKernel E) (x : BSeq E) (n : ℕ) :
    K.toBoundedSequence x n = K.row n x :=
  rfl

/-- The two-sided Green construction is linear before its continuity estimate
is attached. -/
def TwoSidedSequenceGreenKernel.toLinearMap
    (K : TwoSidedSequenceGreenKernel E) : BSeq E →ₗ[ℝ] BSeq E where
  toFun := K.toBoundedSequence
  map_add' x y := by
    ext n
    simp [TwoSidedSequenceGreenKernel.toBoundedSequence_apply]
  map_smul' c x := by
    ext n
    simp [TwoSidedSequenceGreenKernel.toBoundedSequence_apply]

/-- The assembled two-sided Green operator on bounded sequences. -/
def TwoSidedSequenceGreenKernel.operator
    (K : TwoSidedSequenceGreenKernel E) : BSeq E →L[ℝ] BSeq E :=
  K.toLinearMap.mkContinuous K.bound fun x ↦ by
    apply (BoundedContinuousFunction.norm_le
      (mul_nonneg K.bound.2 (norm_nonneg x))).2
    intro n
    exact (K.row n).le_opNorm x |>.trans <|
      mul_le_mul_of_nonneg_right (K.norm_row_le n) (norm_nonneg x)

@[simp]
theorem TwoSidedSequenceGreenKernel.operator_apply
    (K : TwoSidedSequenceGreenKernel E) (x : BSeq E) (n : ℕ) :
    K.operator x n = K.row n x :=
  rfl

/-- The retained operator norm is no larger than the certified uniform
row-sum bound. -/
theorem TwoSidedSequenceGreenKernel.norm_operator_le
    (K : TwoSidedSequenceGreenKernel E) :
    ‖K.operator‖ ≤ K.bound := by
  apply ContinuousLinearMap.opNorm_le_bound K.operator K.bound.2
  intro x
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg K.bound.2 (norm_nonneg x))).2
  intro n
  exact (K.row n).le_opNorm x |>.trans <|
    mul_le_mul_of_nonneg_right (K.norm_row_le n) (norm_nonneg x)

end

end ProofProject
