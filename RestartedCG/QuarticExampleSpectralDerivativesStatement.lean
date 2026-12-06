module

public import RestartedCG.QuarticExampleDataStatement
public import RestartedCG.QuarticExampleRootJetBoundsStatement
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The eight SPD nodes used in (S.9.1), in the required core-first order. -/
noncomputable def prescribedParametricNode (i : Fin 8) (q : ℝ) : ℝ :=
  (if i.val < 6 then restartFourMinusRootBranch q (prescribedSelectedIndex i)
   else restartFourPlusRootBranch q (prescribedSelectedIndex i)) + 5

/-- A single geometric derivative bound for the actual eight node branches.
Its exponent dominates the separate bounds of (S.4.10). -/
def PrescribedSpectralDerivativeBounds : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ i : Fin 8,
    prescribedParametricNode i q ∈ Set.Ioo 1 10 ∧
    AnalyticAt ℝ (prescribedParametricNode i) q ∧
    (∀ k ≤ 5,
      ‖iteratedFDeriv ℝ k (prescribedParametricNode i) q‖ ≤
        16 * (supplementDyadic 120) ^ k)

end ForsytheCG