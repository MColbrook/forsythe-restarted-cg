module

public import ProofProject.WeightedDichotomyGreenKernel

@[expose] public section


/-!
# Elementary operator-norm bounds for weighted dichotomy rows
-/

namespace ProofProject

noncomputable section

open scoped BoundedContinuousFunction

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "BSeq" => BoundedContinuousFunction ℕ

private theorem norm_boundedSequence_evalCLM_le_one (k : ℕ) :
    ‖(BoundedContinuousFunction.evalCLM ℝ k : BSeq E →L[ℝ] E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa using BoundedContinuousFunction.norm_coe_le_norm x k

theorem norm_weightedDichotomyStableRow_le
    (D : DiscreteDichotomyEvolution E) (weight scale : ℕ → ℝ)
    (n k : ℕ) :
    ‖weightedDichotomyStableRow D weight scale n k‖ ≤
      |weight n * scale k| * ‖D.stable n k‖ := by
  rw [weightedDichotomyStableRow, norm_smul, Real.norm_eq_abs]
  gcongr
  calc
    ‖(D.stable n k).comp (BoundedContinuousFunction.evalCLM ℝ k)‖ ≤
        ‖D.stable n k‖ *
          ‖(BoundedContinuousFunction.evalCLM ℝ k : BSeq E →L[ℝ] E)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖D.stable n k‖ * 1 := by
      gcongr
      exact norm_boundedSequence_evalCLM_le_one k
    _ = ‖D.stable n k‖ := mul_one _

theorem norm_weightedDichotomyTerminalRow_le
    (D : DiscreteDichotomyEvolution E) (weight scale : ℕ → ℝ)
    (n j : ℕ) :
    ‖weightedDichotomyTerminalRow D weight scale n j‖ ≤
      |weight n * scale (n + j)| * ‖D.terminal n (n + j)‖ := by
  rw [weightedDichotomyTerminalRow, norm_smul, Real.norm_eq_abs]
  gcongr
  calc
    ‖(D.terminal n (n + j)).comp
        (BoundedContinuousFunction.evalCLM ℝ (n + j))‖ ≤
        ‖D.terminal n (n + j)‖ *
          ‖(BoundedContinuousFunction.evalCLM ℝ (n + j) :
            BSeq E →L[ℝ] E)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖D.terminal n (n + j)‖ * 1 := by
      gcongr
      exact norm_boundedSequence_evalCLM_le_one (n + j)
    _ = ‖D.terminal n (n + j)‖ := mul_one _

end

end ProofProject
