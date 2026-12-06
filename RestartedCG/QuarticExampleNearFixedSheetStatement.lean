module

public import RestartedCG.QuarticExampleRawRestartJetStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

/-- A signed restart near a normalized fixed phase has the quantitative
regularity margins used in the S.4 derivative proof. -/
def PrescribedSignedRegularNearPhase : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ (w₀ w : Fin 8 → ℝ),
    (∀ i, 0 ≤ w₀ i) → (∑ i, w₀ i) = 1 →
    ∀ select : Fin 4 → Fin 8,
    (∀ i, supplementDyadic (-21) ≤ w₀ (select i)) →
    (∀ i j, i ≠ j → 1 < |prescribedParametricNode (select i) q -
      prescribedParametricNode (select j) q|) →
    ‖w - w₀‖ ≤ supplementDyadic (-900000) →
    (∀ i, supplementDyadic (-30) < |prescribedJointResidualFactor i (q, w₀)|) →
    supplementDyadic (-79) < prescribedJointRawNormalization (q, w₀) →
    ‖w‖ ≤ 2 ∧ supplementDyadic (-209) < |(prescribedJointGram (q, w)).det| ∧
    supplementDyadic (-80) < prescribedJointRawNormalization (q, w) ∧
    (∀ i, supplementDyadic (-31) < |prescribedJointResidualFactor i (q, w)|) ∧
    (‖w - w₀‖ ≤ 4 * supplementDyadic (-1000000) →
      ‖prescribedJointRawRestart (q, w) - prescribedJointRawRestart (q, w₀)‖ <
        supplementDyadic (-900000))

/-- The quantitative distance estimate in the signed chart, including
the margin and residual estimates for the next phase. -/
def PrescribedSignedDistanceNearPhase : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ (w₀ w : Fin 8 → ℝ),
    (∀ i, 0 ≤ w₀ i) → (∑ i, w₀ i) = 1 →
    ∀ select : Fin 4 → Fin 8,
    (∀ i, supplementDyadic (-21) ≤ w₀ (select i)) →
    (∀ i j, i ≠ j → 1 < |prescribedParametricNode (select i) q -
      prescribedParametricNode (select j) q|) →
    ‖w - w₀‖ ≤ supplementDyadic (-900000) →
    (∀ i, supplementDyadic (-30) < |prescribedJointResidualFactor i (q, w₀)|) →
    supplementDyadic (-79) < prescribedJointRawNormalization (q, w₀) →
    ‖w‖ ≤ 2 ∧ supplementDyadic (-209) < |(prescribedJointGram (q, w)).det| ∧
    supplementDyadic (-80) < prescribedJointRawNormalization (q, w) ∧
    (∀ i, supplementDyadic (-31) < |prescribedJointResidualFactor i (q, w)|) ∧
    ‖prescribedJointRawRestart (q, w) - prescribedJointRawRestart (q, w₀)‖ ≤
      supplementDyadic 325 * ‖w - w₀‖ ∧
    (‖w - w₀‖ ≤ 4 * supplementDyadic (-1000000) →
      ‖prescribedJointRawRestart (q, w) - prescribedJointRawRestart (q, w₀)‖ <
        supplementDyadic (-900000))

end ForsytheCG