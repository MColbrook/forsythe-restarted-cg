module

public import RestartedCG.QuarticExampleRawRestartJetStatement
public import RestartedCG.QuarticExampleChartSlopeStatement
public import ProofProject.RestartFourFixedSheetReturn
public import ProofProject.RestartFourExactRescaledReturn

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The signed moment-solve map agrees with the two fixed phases on the
full chart interval. The formula keeps the normalization at the shifted
origin in each phase. -/
def PrescribedLiteralFixedSheet : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar ω : ℝ),
    let d := restartFourDataOf α c v qStar ω
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ a : ℝ,
    |a - α q| ≤ supplementDyadic (-24) →
    let wP := restartFourEmbeddedWeightP d q a
    let wQ := restartFourEmbeddedWeightQ d q a
    (∀ i, prescribedJointResidualFactor i (q, wP) =
      (restartFourP.eval (-5))⁻¹ * restartFourP.eval (restartFourSelectedSpectrum d q i)) ∧
    (∀ i, prescribedJointResidualFactor i (q, wQ) =
      ((restartFourQ q).eval (-5))⁻¹ * (restartFourQ q).eval (restartFourSelectedSpectrum d q i)) ∧
    prescribedJointRawRestart (q, wP) = wQ ∧
    prescribedJointRawRestart (q, wQ) = wP

end ForsytheCG