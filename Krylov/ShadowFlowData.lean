module
public import Mathlib
@[expose] public section
noncomputable section
open Set
namespace KrylovAnalysis.FlowComparison
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Jet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × (E →L[ℝ] E)
def field (G : E → E) (u : Jet E) : Jet E := (G u.1,(fderiv ℝ G u.1).comp u.2)
def curve (Φ : ℝ → E → E) (t : ℝ) (x : E) : Jet E := (Φ t x,fderiv ℝ (Φ t) x)

/-- Uniform local bounds of the flow and the equation of first variation
over a compact set of initial points and one finite time interval. -/
structure Tube (U : Set E) (G : E → E) (Φ : ℝ → E → E) (K : Set E) (H r M : ℝ) : Prop where
  initial : ∀ x∈K,curve Φ 0 x=(x,1)
  domain : ∀ x∈K,∀ t∈Icc 0 H,∀ z∈Metric.closedBall (curve Φ t x) r,z.1∈U
  matrix : ∀ x∈K,∀ t∈Icc 0 H,∀ z∈Metric.closedBall (curve Φ t x) r,‖z.2‖≤M
  spatial : ∀ x∈K,∀ t∈Icc 0 H,∀ z∈Metric.closedBall (curve Φ t x) r,
    ‖field G z-field G (curve Φ t x)‖ ≤ M*‖z-curve Φ t x‖
  time : ∀ x∈K,∀ t∈Icc 0 H,∀ u∈Icc 0 H,‖curve Φ t x-curve Φ u x‖ ≤ M*|t-u|
  taylor : ∀ x∈K,∀ t∈Icc 0 H,∀ h,0≤h → t+h≤H →
    ‖curve Φ (t+h) x-(curve Φ t x+h • field G (curve Φ t x))‖ ≤ M*h^2

end KrylovAnalysis.FlowComparison
