module

public import RestartedCG.RealizedReturnRescalingStatement
public import ProofProject.TwoRestartLogExternalCoordinates

@[expose] public section


namespace RestartedCG

open ProofProject Filter
open scoped Topology

/-- The physical Euler velocity at the state represented by `z`. The
last two components apply the derivative of the exponential chart to the
logarithmic Euler velocity. -/
noncomputable def physicalEulerVelocity {s : ℕ} (source : SpectralElevatableHopfConfiguration s)
    (q : ℝ) (z : Fin (s + 3) → ℝ) : Fin (s + 3) → ℝ :=
  let F := spectralLeadingJoint source (q, z)
  scalarHopfStateJoin source.restart_ge_two (scalarHopfStateA F) (scalarHopfStateU F)
    (scalarHopfStateB F) (fun g ↦ source.germ.amplitude q g * Real.exp (scalarHopfStatePhi z g) *
      scalarHopfStatePhi F g)

/-- The exact physical-mass return has an analytic second-order remainder
after expressing its input in the local logarithmic chart. -/
def physicalReturnRemainderStatement : Prop :=
  ∀ (s : ℕ) (configuration : TwoRestartRealizedRegularHopfConfiguration s),
    let source := configuration.regular.source
    let base := ((source.parameter, source.germ.equilibrium source.restart_ge_two source.parameter), (0 : ℝ))
    ∃ (R : (ℝ × (Fin (s + 3) → ℝ)) × ℝ → (Fin (s + 3) → ℝ)) (r C : ℝ),
      0 < r ∧ 0 ≤ C ∧ AnalyticAt ℝ R base ∧
      (∀ x ∈ Metric.closedBall base r, AnalyticAt ℝ R x ∧ ‖R x‖ ≤ C ∧ ‖fderiv ℝ R x‖ ≤ C) ∧
      (∀ᶠ x in 𝓝 base, ∀ n : ℕ, 1 ≤ n → x.2 = (n : ℝ)⁻¹ →
        twoRestartLogExternalToPhysical source x.1.1
          (twoRestartCurrentExactLogRescaledReturn source configuration.regular.phase_coprime
            x.1.1 n x.1.2) =
        twoRestartLogExternalToPhysical source x.1.1 x.1.2 +
          x.2 • physicalEulerVelocity source x.1.1 x.1.2 + x.2 ^ 2 • R x)

end RestartedCG
