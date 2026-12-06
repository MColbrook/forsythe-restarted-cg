module

public import RestartedCG.QuarticExampleTimeCoefficientStatement
public import RestartedCG.QuarticExampleLeadingFieldJetStatement
public import RestartedCG.QuarticExampleLiteralCoreJetStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- Exact constant, linear and quadratic physical-time coefficients of the raw return on the
weighted ray, and the first normal block. The second coefficient is the half-Hessian in the
weight-one direction plus the first derivative in the weight-two direction. -/
def PrescribedFirstTimeJets : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ z : Fin 7 → ℝ,
    |z 0 - α q| ≤ supplementDyadic (-24) → ‖z‖ ≤ prescribedTimeMagnitude →
    let x := (q, z)
    let b := prescribedChartBase x
    let V := prescribedWeightOneDirections x
    let E := prescribedWeightTwoDirections x
    let F := prescribedConjugatedReturn d
    let A := fderiv ℝ F b
    let B := fderiv ℝ (fderiv ℝ F) b
    prescribedTimeTaylorCoefficient d 0 x = (q, prescribedRawSheet (z 0)) ∧
    prescribedTimeTaylorCoefficient d 1 x = A V ∧
    prescribedTimeTaylorCoefficient d 2 x = (2 : ℝ)⁻¹ • (B V V) + A E ∧
    ∀ i : Fin 4, (prescribedTimeTaylorCoefficient d 1 x).2 (prescribedCoreNormalChartIndex i) =
      z (prescribedCoreNormalChartIndex i)

end ForsytheCG
