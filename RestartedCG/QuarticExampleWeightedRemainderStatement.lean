module

public import RestartedCG.QuarticExampleTimeCoefficientBoundsStatement

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

open ProofProject

noncomputable def prescribedRemainderHead (x : PrescribedRawResult) : Fin 7 → ℝ :=
  ![x.2 0, 0, 0, 0, 0, 0, 0]

noncomputable def prescribedRemainderCore (x : PrescribedRawResult) : Fin 7 → ℝ :=
  ![0, x.2 1, x.2 2, x.2 3, x.2 4, 0, 0]

noncomputable def prescribedRemainderExterior (x : PrescribedRawResult) : Fin 7 → ℝ :=
  ![0, 0, 0, 0, 0, x.2 5, x.2 6]

/-- The order-two remainder assembled after dividing the normal and
exterior rows by their powers of the time scale. -/
noncomputable def prescribedWeightedRemainder (d : RestartFourAlgebraicData)
    (t : ℝ) (x : PrescribedTimeState) : Fin 7 → ℝ :=
  let R (m : ℕ) := prescribedTimeTaylorRemainder d m t x
  let C (m : ℕ) := prescribedTimeTaylorCoefficient d m x
  prescribedRemainderHead (R 1) +
  prescribedRemainderCore (C 2) + (1 + t) • prescribedRemainderCore (R 2) +
  prescribedRemainderExterior x +
  (2 + t) • prescribedRemainderExterior (C 3) +
  (1 + t)^2 • prescribedRemainderExterior (R 3)

/-- The remainder and its first derivatives in the state and parameter are bounded by
\(2^{3000000}\). -/
def PrescribedWeightedRemainderBounds : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (t : ℝ) (z : Fin 7 → ℝ),
    |z 0 - α q| ≤ supplementDyadic (-24) →
    ‖z‖ ≤ prescribedTimeMagnitude → |t| ≤ supplementDyadic (-2000000) →
    let R := prescribedWeightedRemainder d t
    DifferentiableAt ℝ R (q, z) ∧
    ‖R (q, z)‖ < supplementDyadic 3000000 ∧
    ‖fderiv ℝ R (q, z)‖ < supplementDyadic 3000000

end ForsytheCG
