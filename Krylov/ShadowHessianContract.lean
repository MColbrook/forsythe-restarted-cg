module
public import Mathlib
@[expose] public section
noncomputable section
namespace KrylovTheorems
open Set Filter
open scoped Topology

/-- Short-time spatial Hessian of the flow on a fixed smaller ball.
The same constant works for all times, in particular for t=1/k. -/
def FlowHessian : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (G : E → E) (Φ : ℝ → E → E) (V : Set (ℝ × E)) (p : E) (r H : ℝ),
    0<r → 0<H → IsOpen U → ContDiffOn ℝ 3 G U → IsOpen V →
    Icc 0 H ×ˢ Metric.closedBall p r ⊆ V → (∀ z∈V,Φ z.1 z.2∈U) →
    ContDiffOn ℝ 2 (Function.uncurry Φ) V →
    (∀ z∈V,HasDerivAt (fun t => Φ t z.2) (G (Φ z.1 z.2)) z.1) →
    (∀ x∈Metric.closedBall p r,Φ 0 =ᶠ[𝓝 x] id) →
    ∃ C : ℝ, 0<C ∧ ∀ t∈Icc 0 H,∀ x∈Metric.closedBall p (r/2),
      DifferentiableAt ℝ (fderiv ℝ (Φ t)) x ∧ ‖fderiv ℝ (fderiv ℝ (Φ t)) x‖ ≤ C*t
end KrylovTheorems
