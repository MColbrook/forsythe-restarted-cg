module

public import RestartedCG.QuarticExampleRawDerivativesStatement

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

/-- The normalized four-step CG weight update at the eight prescribed nodes. -/
noncomputable def prescribedJointRawRestart (x : ℝ × (Fin 8 → ℝ)) (i : Fin 8) : ℝ :=
  prescribedJointRawNumerator i x / prescribedJointRawNormalization x

/-- The joint operator-norm estimate (S.4.18) for one signed restart,
on the domain where the explicit determinant and normalization margins hold. -/
def PrescribedJointRawRestartDerivativeBounds : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ w : Fin 8 → ℝ, ‖w‖ ≤ 2 →
    supplementDyadic (-209) < |(prescribedJointGram (q, w)).det| →
    supplementDyadic (-80) < prescribedJointRawNormalization (q, w) →
    ContDiffAt ℝ 5 prescribedJointRawRestart (q, w) ∧
    ∀ k ≤ 5,
      ‖iteratedFDeriv ℝ k prescribedJointRawRestart (q, w)‖ <
        supplementDyadic (50000 * ((k : ℤ) + 1))

/-- The coefficient estimate for the derivatives before composition with both affine charts. -/
def PrescribedJointRawRestartSharpJet : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ w : Fin 8 → ℝ, ‖w‖ ≤ 2 →
    supplementDyadic (-209) < |(prescribedJointGram (q, w)).det| →
    supplementDyadic (-80) < prescribedJointRawNormalization (q, w) →
    ContDiffAt ℝ 5 prescribedJointRawRestart (q, w) ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k prescribedJointRawRestart (q, w)‖ ≤
      supplementDyadic (40520 + 40021 * (k : ℤ))

end ForsytheCG