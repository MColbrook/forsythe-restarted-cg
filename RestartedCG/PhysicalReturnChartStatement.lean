module

public import RestartedCG.PhysicalReturnRemainderStatement

@[expose] public section


namespace RestartedCG

open ProofProject Filter
open scoped Topology

/-- The exact physical rescaled map, conjugating the logarithmic return
by the analytic change between positive masses and logarithms. -/
noncomputable def realizedPhysicalReturn {s : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration s)
    (q : ℝ) (n : ℕ) (w : Fin (s + 3) → ℝ) : Fin (s + 3) → ℝ :=
  let source := configuration.regular.source
  twoRestartLogExternalToPhysical source q
    (twoRestartCurrentExactLogRescaledReturn source configuration.regular.phase_coprime
      q n (twoRestartPhysicalExternalToLog source q w))

/-- An analytic remainder and a uniform first-derivative bound in the rescaled physical
coordinates `(a,u,B,e)`. -/
def physicalReturnChartStatement : Prop :=
  ∀ (s : ℕ) (configuration : TwoRestartRealizedRegularHopfConfiguration s),
    let source := configuration.regular.source
    let w₀ := twoRestartLogExternalToPhysical source source.parameter
      (source.germ.equilibrium source.restart_ge_two source.parameter)
    let base := ((source.parameter, w₀), (0 : ℝ))
    ∃ (R : (ℝ × (Fin (s + 3) → ℝ)) × ℝ → (Fin (s + 3) → ℝ)) (r C : ℝ),
      0 < r ∧ 0 ≤ C ∧ AnalyticAt ℝ R base ∧
      (∀ x ∈ Metric.closedBall base r, AnalyticAt ℝ R x ∧ ‖R x‖ ≤ C ∧ ‖fderiv ℝ R x‖ ≤ C) ∧
      (∀ᶠ x in 𝓝 base, ∀ n : ℕ, 1 ≤ n → x.2 = (n : ℝ)⁻¹ →
        realizedPhysicalReturn configuration x.1.1 n x.1.2 =
          x.1.2 + x.2 • physicalEulerVelocity source x.1.1
            (twoRestartPhysicalExternalToLog source x.1.1 x.1.2) + x.2 ^ 2 • R x)

end RestartedCG
