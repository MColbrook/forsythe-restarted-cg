module

public import RestartedCG.QuarticExampleCoefficientDerivativesStatement
public import RestartedCG.QuarticExampleRawUpdateStatement

@[expose] public section


open scoped BigOperators ContDiff

namespace ForsytheCG

open ProofProject

noncomputable def prescribedJointResidualFactor (i : Fin 8) (x : ℝ × (Fin 8 → ℝ)) : ℝ :=
  prescribedRawFactor (fun j ↦ prescribedJointCoefficient j x) (prescribedParametricNode i x.1)

noncomputable def prescribedJointRawNumerator (i : Fin 8) (x : ℝ × (Fin 8 → ℝ)) : ℝ :=
  x.2 i * prescribedJointResidualFactor i x ^ 2

noncomputable def prescribedJointRawNormalization (x : ℝ × (Fin 8 → ℝ)) : ℝ :=
  ∑ i, prescribedJointRawNumerator i x

/-- Uniform joint derivative estimates for the exact residual factors,
signed numerators, and denominator used in (S.4.18). -/
def PrescribedJointRawDerivativeBounds : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ w : Fin 8 → ℝ, ‖w‖ ≤ 2 →
    supplementDyadic (-209) < |(prescribedJointGram (q, w)).det| →
    (∀ i : Fin 8, ContDiffAt ℝ 5 (prescribedJointResidualFactor i) (q, w) ∧
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (prescribedJointResidualFactor i) (q, w)‖ <
        supplementDyadic 20000) ∧
    (∀ i : Fin 8, ContDiffAt ℝ 5 (prescribedJointRawNumerator i) (q, w) ∧
      ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (prescribedJointRawNumerator i) (q, w)‖ <
        supplementDyadic 40020) ∧
    ContDiffAt ℝ 5 prescribedJointRawNormalization (q, w) ∧
    (∀ k ≤ 5, ‖iteratedFDeriv ℝ k prescribedJointRawNormalization (q, w)‖ <
      supplementDyadic 40020)

end ForsytheCG