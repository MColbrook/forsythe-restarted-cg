module

public import RestartedCG.QuarticExampleRawRestartJetStatement

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

noncomputable def prescribedJointRawStep (x : ℝ × (Fin 8 → ℝ)) : ℝ × (Fin 8 → ℝ) :=
  (x.1, prescribedJointRawRestart x)

noncomputable def prescribedJointRawReturn (x : ℝ × (Fin 8 → ℝ)) : ℝ × (Fin 8 → ℝ) :=
  prescribedJointRawStep (prescribedJointRawStep x)

/-- Fifth-order S.4 composition estimate before the two affine weight
charts, on the explicit domain where both signed restarts are regular. -/
def PrescribedTwoRestartDerivativeBounds : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ w : Fin 8 → ℝ,
    let x := (q, w)
    let y := prescribedJointRawStep x
    ‖w‖ ≤ 2 → ‖y.2‖ ≤ 2 →
    supplementDyadic (-209) < |(prescribedJointGram x).det| →
    supplementDyadic (-209) < |(prescribedJointGram y).det| →
    supplementDyadic (-80) < prescribedJointRawNormalization x →
    supplementDyadic (-80) < prescribedJointRawNormalization y →
    ContDiffAt ℝ 5 prescribedJointRawReturn x ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k prescribedJointRawReturn x‖ <
      supplementDyadic (50000 * (1 + 3 * (k : ℤ)) + 8)

/-- Sharper joint derivative estimate from the coefficient and normalization bounds, used before
composing the two affine coordinate maps. -/
def PrescribedTwoRestartSharpJet : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ w : Fin 8 → ℝ,
    let x := (q, w)
    let y := prescribedJointRawStep x
    ‖w‖ ≤ 2 → ‖y.2‖ ≤ 2 →
    supplementDyadic (-209) < |(prescribedJointGram x).det| →
    supplementDyadic (-209) < |(prescribedJointGram y).det| →
    supplementDyadic (-80) < prescribedJointRawNormalization x →
    supplementDyadic (-80) < prescribedJointRawNormalization y →
    ContDiffAt ℝ 5 prescribedJointRawReturn x ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k prescribedJointRawReturn x‖ <
      supplementDyadic (40528 + 120562 * (k : ℤ))

end ForsytheCG