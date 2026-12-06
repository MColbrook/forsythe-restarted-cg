module

public import RestartedCG.QuarticExampleWeightedTaylorExpansionStatement
public import RestartedCG.QuarticExampleExteriorTimeJetsStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- Expansion (S.4.7) of the rescaled return at nonzero signed times, with the joint state and
parameter estimate (S.4.8) for the remainder. The state bound follows from (S.4.2e). -/
def PrescribedExactWeightedExpansion : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (t : ℝ) (z : Fin 7 → ℝ),
    |z 0 - α q| ≤ supplementDyadic (-24) →
    ‖z‖ ≤ prescribedTimeMagnitude → |t| ≤ supplementDyadic (-2000000) →
    let R := prescribedWeightedRemainder d t
    (t ≠ 0 → prescribedWeightRescaledReturn d t q z =
      z + t • prescribedLeadingWeightField d (q,z) + t ^ 2 • R (q,z)) ∧
    DifferentiableAt ℝ R (q,z) ∧
    ‖R (q,z)‖ < supplementDyadic 3000000 ∧
    ‖fderiv ℝ R (q,z)‖ < supplementDyadic 3000000

end ForsytheCG
