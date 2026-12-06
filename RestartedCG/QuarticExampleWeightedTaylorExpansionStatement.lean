module

public import RestartedCG.QuarticExampleWeightedRemainderStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The leading vector obtained directly from the physical Taylor
coefficients. On the fixed sheet the coefficients of lower order are
prescribed by the exact core and exterior linearizations. -/
noncomputable def prescribedWeightedTimeField (d : RestartFourAlgebraicData)
    (x : PrescribedTimeState) : Fin 7 → ℝ :=
  prescribedRemainderHead (prescribedTimeTaylorCoefficient d 1 x) +
  prescribedRemainderCore (x + prescribedTimeTaylorCoefficient d 2 x) +
  prescribedRemainderExterior ((2 : ℝ) • x + prescribedTimeTaylorCoefficient d 3 x)

/-- The constant, linear and quadratic terms of the rowwise expansion (S.4.7) at the base point. -/
def PrescribedWeightedTaylorExpansion : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (t : ℝ) (z : Fin 7 → ℝ),
    |z 0 - α q| ≤ supplementDyadic (-24) →
    ‖z‖ ≤ prescribedTimeMagnitude → |t| ≤ supplementDyadic (-2000000) → t ≠ 0 →
    let C (m : ℕ) := (prescribedTimeTaylorCoefficient d m (q, z)).2
    C 0 = prescribedRawSheet (z 0) →
    (∀ i : Fin 7, 1 ≤ i.val → i.val ≤ 4 → C 1 i = z i) →
    (∀ i : Fin 7, 5 ≤ i.val → C 1 i = 0 ∧ C 2 i = z i) →
    prescribedWeightRescaledReturn d t q z =
      z + t • prescribedWeightedTimeField d (q, z) +
        t ^ 2 • prescribedWeightedRemainder d t (q, z)

end ForsytheCG
