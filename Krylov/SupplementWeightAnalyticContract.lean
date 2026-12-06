module
public import RestartedCG.QuarticExampleExactWeightTimeDerivativeStatement

@[expose] public section
noncomputable section
namespace ForsytheKrylov.SupplementWeightAnalyticContract
open ForsytheCG ProofProject

/-- Joint analytic extensions of the exact signed map and the remainder in (S.4.7).
The state norm bound is the enclosure used for the box in (S.4.6). The same
functions work at positive, negative and zero scales, including the boundary. -/
def SignedWeightAnalytic : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∃ R Φ : PrescribedTimeState × ℝ → Fin 7 → ℝ,
      ∀ q ∈ restartFourQInterval, ∀ (t : ℝ) (z : Fin 7 → ℝ),
        |z 0 - α q| ≤ supplementDyadic (-24) → ‖z‖ ≤ prescribedTimeMagnitude →
        |t| ≤ supplementDyadic (-2000000) →
        let p : PrescribedTimeState × ℝ := ((q,z),t)
        AnalyticAt ℝ R p ∧ AnalyticAt ℝ Φ p ∧
          R p = prescribedWeightedRemainder d t (q,z) ∧
          Φ p = prescribedWeightReturnExtended d q (t,z) ∧
          Φ p = z + t • prescribedLeadingWeightField d (q,z) + t^2 • R p

end ForsytheKrylov.SupplementWeightAnalyticContract
