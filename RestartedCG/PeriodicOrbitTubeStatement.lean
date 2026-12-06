module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- Uniform bounds on the closed balls around a periodic orbit. The two
Lipschitz bounds are required only within an individual ball. -/
structure PeriodicOrbitTubeData {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (G : E → E) (γ : ℝ → E) (r M : ℝ) : Prop where
  ball_subset : ∀ t, Metric.closedBall (γ t) r ⊆ U
  value_bound : ∀ t x, x ∈ Metric.closedBall (γ t) r → ‖G x‖ ≤ M
  derivative_bound : ∀ t x, x ∈ Metric.closedBall (γ t) r → ‖fderiv ℝ G x‖ ≤ M
  second_derivative_bound : ∀ t x, x ∈ Metric.closedBall (γ t) r →
    ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ M
  state_lipschitz : ∀ t x y, x ∈ Metric.closedBall (γ t) r →
    y ∈ Metric.closedBall (γ t) r → ‖G x - G y‖ ≤ M * ‖x - y‖
  derivative_lipschitz : ∀ t x y, x ∈ Metric.closedBall (γ t) r →
    y ∈ Metric.closedBall (γ t) r → ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ M * ‖x - y‖
  orbit_lipschitz : ∀ s t : ℝ, ‖γ s - γ t‖ ≤ M * |s - t|
  velocity_lipschitz : ∀ s t : ℝ, ‖G (γ s) - G (γ t)‖ ≤ M ^ 2 * |s - t|
  variational_lipschitz : ∀ s t : ℝ,
    ‖fderiv ℝ G (γ s) - fderiv ℝ G (γ t)‖ ≤ M ^ 2 * |s - t|
  euler_defect : ∀ t h : ℝ, ‖γ (t + h) - γ t - h • G (γ t)‖ ≤ M ^ 2 * h ^ 2

/-- The smoothness and periodicity hypotheses in the main-paper
shadowing lemma give uniform estimates on a tube around the orbit. -/
def PeriodicOrbitTubeBounds : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (U : Set E) (G : E → E) (γ : ℝ → E) (T : ℝ),
      IsOpen U → ContDiffOn ℝ 3 G U → 0 < T → Function.Periodic γ T →
      (∀ t, γ t ∈ U ∧ HasDerivAt γ (G (γ t)) t) →
      ∃ r M : ℝ, 0 < r ∧ 1 ≤ M ∧ PeriodicOrbitTubeData U G γ r M

end ForsytheCG
