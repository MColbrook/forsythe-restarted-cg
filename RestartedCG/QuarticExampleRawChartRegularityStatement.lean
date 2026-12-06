module

public import RestartedCG.QuarticExampleTwoRestartJetStatement
public import RestartedCG.QuarticExampleLiteralFixedSheetStatement

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

/-- Regularity of both signed restarts throughout the actual raw
state box (S.4.3), before the affine output coordinate change. -/
def PrescribedRawChartRegularity : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (a : ℝ) (ζ : Fin 4 → ℝ) (E : Fin 2 → ℝ),
    |a - α q| ≤ supplementDyadic (-24) →
    ‖ζ‖ + |E 0| + |E 1| ≤ supplementDyadic (-1000000) →
    let x := (q, prescribedRawWeights d q a ζ E)
    let y := prescribedJointRawStep x
    (∀ i, supplementDyadic (-31) < |prescribedJointResidualFactor i x| ∧
      supplementDyadic (-31) < |prescribedJointResidualFactor i y|) ∧
    ContDiffAt ℝ 5 prescribedJointRawReturn x ∧
    (∀ k ≤ 5, ‖iteratedFDeriv ℝ k prescribedJointRawReturn x‖ <
      supplementDyadic (50000 * (1 + 3 * (k : ℤ)) + 8))

/-- Derivative bounds for the unscaled signed return and a bound on its output for the affine
chart. -/
def PrescribedRawChartSharpRegularity : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (a : ℝ) (ζ : Fin 4 → ℝ) (E : Fin 2 → ℝ),
    |a - α q| ≤ supplementDyadic (-24) →
    ‖ζ‖ + |E 0| + |E 1| ≤ supplementDyadic (-1000000) →
    let x := (q, prescribedRawWeights d q a ζ E)
    let y := prescribedJointRawStep x
    (∀ i, supplementDyadic (-31) < |prescribedJointResidualFactor i x| ∧
      supplementDyadic (-31) < |prescribedJointResidualFactor i y|) ∧
    ‖(prescribedJointRawReturn x).2‖ ≤ 2 ∧
    ContDiffAt ℝ 5 prescribedJointRawReturn x ∧
    (∀ k ≤ 5, ‖iteratedFDeriv ℝ k prescribedJointRawReturn x‖ <
      supplementDyadic (40528 + 120562 * (k : ℤ)))

/-- Both Gram determinants and both normalizations are nonzero for
the actual two-phase restart on the signed raw chart. -/
def PrescribedRawChartPhaseData : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (a : ℝ) (ζ : Fin 4 → ℝ) (E : Fin 2 → ℝ),
    |a - α q| ≤ supplementDyadic (-24) →
    ‖ζ‖ + |E 0| + |E 1| ≤ supplementDyadic (-1000000) →
    let x := (q, prescribedRawWeights d q a ζ E)
    let y := prescribedJointRawStep x
    (∀ i, supplementDyadic (-31) < |prescribedJointResidualFactor i x| ∧
      supplementDyadic (-31) < |prescribedJointResidualFactor i y|) ∧
    (prescribedJointGram x).det ≠ 0 ∧ (prescribedJointGram y).det ≠ 0 ∧
    0 < prescribedJointRawNormalization x ∧ 0 < prescribedJointRawNormalization y ∧
    ‖(prescribedJointRawReturn x).2‖ ≤ 2 ∧
    ContDiffAt ℝ 5 prescribedJointRawReturn x ∧
    (∀ k ≤ 5, ‖iteratedFDeriv ℝ k prescribedJointRawReturn x‖ <
      supplementDyadic (40528 + 120562 * (k : ℤ)))

end ForsytheCG
