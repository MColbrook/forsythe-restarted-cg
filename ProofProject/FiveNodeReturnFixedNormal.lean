module

public import ProofProject.FiveNodeActualFaceDrift

@[expose] public section


/-!
# Exact fixedness of the five-node zero-normal sheet

The full two-block profile immediately shows that the reciprocal moment
normal is an exact defining function for the five-node fixed sheet.  This
small function-level lemma is useful when a six-node endpoint face is
identified with its adjacent five-node return.
-/

namespace ProofProject

noncomputable section

/-- A positive probability weight on five distinct nodes is fixed by the
two-block return whenever its reciprocal moment normal vanishes. -/
theorem fiveNode_threeStepWeightReturn_eq_self_of_momentNormal_eq_zero
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i : Fin 5, w i = 1)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0)
    (hnormal : fiveNodeMomentNormal lam w (fiveNodePivot lam w) = 0) :
    threeStepWeightReturn lam w = w := by
  funext i
  rw [fiveNode_threeStepWeightReturn_profile hlam hw hsum heval i]
  simp [fiveNodePivotDisplacement, fiveNodeReturnNormalization, hnormal]

end

end ProofProject
