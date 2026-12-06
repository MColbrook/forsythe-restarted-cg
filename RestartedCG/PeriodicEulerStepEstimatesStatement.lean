module

public import RestartedCG.PeriodicOrbitTubeStatement

@[expose] public section


namespace ForsytheCG

/-- One-step state and derivative estimates along the periodic reference
orbit, with a squared-step consistency error. -/
def PeriodicEulerStepEstimates : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (U : Set E) (G : E → E) (γ : ℝ → E) (r M : ℝ),
      PeriodicOrbitTubeData U G γ r M →
      ∀ (F : E → E) (x : E) (t h C : ℝ),
        x ∈ Metric.closedBall (γ t) r → 0 ≤ C → 0 ≤ h → h ≤ 1 →
        ‖F x - (x + h • G x)‖ ≤ C * h ^ 2 →
        ‖fderiv ℝ F x - (1 + h • fderiv ℝ G x)‖ ≤ C * h ^ 2 →
        ‖F x - γ (t + h)‖ ≤ (1 + M * h) * ‖x - γ t‖ + (C + M ^ 2) * h ^ 2 ∧
        ‖fderiv ℝ F x‖ ≤ 1 + (M + C) * h ∧
        ‖fderiv ℝ F x - (1 + h • fderiv ℝ G (γ t))‖ ≤
          M * h * ‖x - γ t‖ + C * h ^ 2

end ForsytheCG
