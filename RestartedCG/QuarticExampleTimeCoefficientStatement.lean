module

public import RestartedCG.QuarticExampleTimeTaylorStatement

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

/-- The normalized-time coefficient is exactly the ordinary Taylor
coefficient of the physical signed return. -/
def PrescribedPhysicalTimeCoefficient : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ z : Fin 7 → ℝ,
    |z 0 - α q| ≤ supplementDyadic (-24) → ‖z‖ ≤ prescribedTimeMagnitude →
    ∀ k ≤ 5, prescribedTimeTaylorCoefficient d k (q, z) =
      (Nat.factorial k : ℝ)⁻¹ • iteratedDeriv k
        (fun t : ℝ ↦ prescribedConjugatedReturn d (q, prescribedWeightScale t z)) 0

end ForsytheCG
