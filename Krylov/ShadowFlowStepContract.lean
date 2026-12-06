module
public import Mathlib
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace KrylovTheorems

/-- The one-step estimate for the exact nonlinear flow on the fixed ball
used in the supplement’s proof of logarithmic shadowing. -/
def LocalFlowSteps : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (G : E → E) (F : ℕ → E → E) (p : E) (r T α : ℝ)
    (V : Set (ℝ × E)) (Φ : ℝ → E → E),
    IsOpen U → ContDiffOn ℝ 3 G U → 0<r → 0<T → 0<α →
    IsOpen V → Icc 0 (T+1) ×ˢ Metric.closedBall p r ⊆ V →
    (∀ v∈V,Φ v.1 v.2∈U) → ContDiffOn ℝ 2 (Function.uncurry Φ) V →
    (∀ v∈V,HasDerivAt (fun t ↦ Φ t v.2) (G (Φ v.1 v.2)) v.1) →
    (∀ x∈Metric.closedBall p r,Φ 0 =ᶠ[𝓝 x] id) →
    (∃ C : ℝ, 0≤C ∧ ∃ n₀ : ℕ, 1≤n₀ ∧ ∀ n≥n₀,
      ContDiffOn ℝ 1 (F n) U ∧ ∀ x∈U,
      ‖F n x-(x+(n:ℝ)⁻¹ • G x)‖ ≤ C/(n:ℝ)^(1+α) ∧
      ‖fderiv ℝ (F n) x-(1+(n:ℝ)⁻¹ • fderiv ℝ G x)‖ ≤ C/(n:ℝ)^(1+α)) →
    ∃ C : ℝ,0<C ∧ ∃ n₀ : ℕ,1≤n₀ ∧ ∀ n≥n₀,∀ x∈Metric.closedBall p r,
      ‖F n x-Φ (n:ℝ)⁻¹ x‖ ≤ C/(n:ℝ)^(1+min α 1) ∧
      ‖fderiv ℝ (F n) x-fderiv ℝ (Φ (n:ℝ)⁻¹) x‖ ≤ C/(n:ℝ)^(1+min α 1)

end KrylovTheorems
