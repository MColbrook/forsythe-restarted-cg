module

public import RestartedCG.QuarticExampleLiteralScalingStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The actual signed return and the exterior multipliers are analytic
on the full regular raw chart used in (S.4.3). -/
def PrescribedAnalyticWeightReturn : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ z : Fin 7 → ℝ,
    let ζ : Fin 4 → ℝ := ![z 1, z 2, z 3, z 4]
    let E : Fin 2 → ℝ := ![z 5, z 6]
    |z 0 - α q| ≤ supplementDyadic (-24) →
    ‖ζ‖ + |E 0| + |E 1| ≤ supplementDyadic (-1000000) →
    AnalyticAt ℝ (prescribedConjugatedReturn d) (q, z) ∧
    ∀ g, AnalyticAt ℝ (fun x ↦ prescribedReturnMultiplier d x g) (q, z)

end ForsytheCG
