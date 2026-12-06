module

public import RestartedCG.QuarticExampleTimeTaylorStatement

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

/-- Joint bounds for the physical time coefficients used after dividing
the normal and exterior rows by their respective scale factors. -/
def PrescribedTimeTaylorCoefficientBounds : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ z : Fin 7 → ℝ,
    |z 0 - α q| ≤ supplementDyadic (-24) → ‖z‖ ≤ prescribedTimeMagnitude →
    ∀ n ≤ 3,
    let p := prescribedTimeTaylorCoefficient d (n + 1)
    DifferentiableAt ℝ p (q, z) ∧
    ‖p (q, z)‖ < supplementDyadic 2950000 ∧
    ‖fderiv ℝ p (q, z)‖ < supplementDyadic 2950000

end ForsytheCG
