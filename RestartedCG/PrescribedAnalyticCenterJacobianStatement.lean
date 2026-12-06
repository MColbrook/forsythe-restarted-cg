module

public import RestartedCG.PrescribedAnalyticWeightFieldStatement

@[expose] public section


open ProofProject Set

namespace ForsytheCG

/-- Analytic dependence of the actual state Jacobian on the parameter
along the selected weight-coordinate equilibrium. -/
def PrescribedAnalyticCenterJacobian : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ (z : ℝ → Fin 7 → ℝ),
      AnalyticOnNhd ℝ z (interior restartFourQInterval) →
      (∀ q ∈ interior restartFourQInterval, |z q 0-α q| ≤ supplementDyadic (-24)) →
      AnalyticOnNhd ℝ (fun q ↦ fderiv ℝ (fun x ↦ prescribedLeadingWeightField d (q,x)) (z q))
        (interior restartFourQInterval)

end ForsytheCG
