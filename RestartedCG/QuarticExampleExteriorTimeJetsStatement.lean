module

public import RestartedCG.QuarticExampleFirstTimeJetsStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The exterior time coefficients used in (S.4.25). The third coefficient is the additive
exterior amplitude times the mixed Hessian entry of the weight map. -/
def PrescribedExteriorTimeJets : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ z : Fin 7 → ℝ,
    |z 0 - α q| ≤ supplementDyadic (-24) → ‖z‖ ≤ prescribedTimeMagnitude →
    ∀ g : Fin 2,
    let x := (q, z)
    let b := prescribedChartBase x
    let V := prescribedWeightOneDirections x
    let F := prescribedConjugatedReturn d
    let B := fderiv ℝ (fderiv ℝ F) b
    let i := prescribedChartExterior g
    let C (k : ℕ) := (prescribedTimeTaylorCoefficient d k x).2 i
    C 1 = 0 ∧ C 2 = z i ∧ C 3 = z i * (B V (prescribedExteriorUnit g)).2 i

end ForsytheCG
