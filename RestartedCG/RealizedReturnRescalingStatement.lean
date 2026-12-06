module

public import ProofProject.TwoRestartRealizedCompatibilityPackaging

@[expose] public section


namespace RestartedCG

open ProofProject Filter
open scoped Topology

/-- The physical scaling before applying the factor-coordinate inverse. The raw normal block has
coordinates `(U,C₊,H_w)`. -/
def rawWeightedScaleStatement : Prop :=
  ∀ (s : ℕ) (source : SpectralElevatableHopfConfiguration s)
    (q t : ℝ) (z : Fin (s + 3) → ℝ),
    let a := scalarHopfStateA z
    let u := scalarHopfStateU z
    let B := scalarHopfStateB z
    let e := fun g ↦ source.germ.amplitude q g * Real.exp (scalarHopfStatePhi z g)
    let base := twoRestartPhaseIntrinsicBase source q a
    let scaled := twoRestartCurrentRealPhysicalScaleState source q t z
    let raw := twoRestartCurrentScalarToRawPhase source q scaled
    raw.1 = a ∧ raw.2 (twoRestartNormalUIndex source.restart_ge_two) = t * u ∧
    (∀ j, raw.2 (twoRestartNormalBIndex source.restart_ge_two j) =
      base.2 (twoRestartNormalBIndex source.restart_ge_two j) + t * B j) ∧
    (∀ g, scalarHopfStatePhi scaled g = t ^ 2 * e g)

/-- The analytic remainder of the rescaled return in the logarithmic external chart, for realized
configurations. Its parameter and state derivatives are uniformly bounded on a fixed closed
ball. -/
def realizedLogReturnRescalingStatement : Prop :=
  ∀ (s : ℕ) (configuration : TwoRestartRealizedRegularHopfConfiguration s),
    let source := configuration.regular.source
    let base := ((source.parameter, source.germ.equilibrium source.restart_ge_two source.parameter), (0 : ℝ))
    ∃ (R : (ℝ × (Fin (s + 3) → ℝ)) × ℝ → (Fin (s + 3) → ℝ)) (r C : ℝ),
      0 < r ∧ 0 ≤ C ∧ AnalyticAt ℝ R base ∧
      (∀ x ∈ Metric.closedBall base r, AnalyticAt ℝ R x ∧ ‖R x‖ ≤ C ∧ ‖fderiv ℝ R x‖ ≤ C) ∧
      (∀ᶠ x in 𝓝 base, ∀ n : ℕ, 1 ≤ n → x.2 = (n : ℝ)⁻¹ →
        twoRestartCurrentExactLogRescaledReturn source configuration.regular.phase_coprime
            x.1.1 n x.1.2 = x.1.2 + (n : ℝ)⁻¹ • spectralLeadingJoint source x.1 +
          ((n : ℝ) ^ 2)⁻¹ • R x)

end RestartedCG
