module

public import RestartedCG.QuarticExampleJointMomentsStatement
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

/-- The raw Gram as a function of the joint parameter and the weights. -/
noncomputable def prescribedJointGram (z : ℝ × (Fin 8 → ℝ)) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun r s ↦ prescribedJointMoment (1 + r.val + s.val) z

/-- Quantitative joint derivative bounds needed for using the adjugate
formula on the moment matrix. -/
def PrescribedJointGramDeterminantDerivatives : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ w : Fin 8 → ℝ, ‖w‖ ≤ 2 → ∀ k ≤ 5,
    ‖iteratedFDeriv ℝ k (fun z ↦ (prescribedJointGram z).det) (q, w)‖ <
      supplementDyadic 2800 ∧
    (∀ a b,
      ‖iteratedFDeriv ℝ k (fun z ↦ (prescribedJointGram z).adjugate a b) (q, w)‖ <
        supplementDyadic 2800)

end ForsytheCG