module
public import RestartedCG.QuarticExampleWeightedRemainderStatement
public import RestartedCG.PrescribedEuclideanFieldStatement

@[expose] public section
noncomputable section
namespace ForsytheKrylov.SupplementEuclideanRemainderContract
open ForsytheCG ProofProject

def euclideanRemainder (d : RestartFourAlgebraicData) (t : ℝ)
    (x : ℝ × EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) :=
  prescribedStateEquiv (prescribedWeightedRemainder d t (x.1,x.2.ofLp))

/-- The remainder estimate (S.4.8) with the Euclidean state norm, jointly
in the state and the parameter. The same bound holds for either sign of t. -/
def EuclideanRemainder : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (t : ℝ) (z : EuclideanSpace ℝ (Fin 7)),
    |z.ofLp 0 - α q| ≤ supplementDyadic (-24) → ‖z.ofLp‖ ≤ prescribedTimeMagnitude →
    |t| ≤ supplementDyadic (-2000000) →
    let R := euclideanRemainder d t
    DifferentiableAt ℝ R (q,z) ∧ ‖R (q,z)‖ < supplementDyadic 3000000 ∧
      ‖fderiv ℝ R (q,z)‖ < supplementDyadic 3000000

end ForsytheKrylov.SupplementEuclideanRemainderContract
