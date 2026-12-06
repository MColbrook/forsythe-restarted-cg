module
public import Mathlib
@[expose] public section
open Set Filter
open scoped Topology
namespace KrylovTheorems

/-- The incremental bound in the proof of logarithmic shadowing. The
constant works for every exact orbit approaching the periodic trajectory. -/
def SharpIncrements : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (G : E → E) (F : ℕ → E → E) (γ : ℝ → E) (T α : ℝ),
    IsOpen U → ContDiffOn ℝ 3 G U → 0<T → Function.Periodic γ T →
    (∀ t,γ t∈U ∧ HasDerivAt γ (G (γ t)) t) → 0<α →
    (∃ M : ℝ,0≤M ∧ ∃ n₀ : ℕ,1≤n₀ ∧ ∀ n≥n₀,∀ x∈U,
      ‖F n x-(x+(n:ℝ)⁻¹ • G x)‖ ≤ M/(n:ℝ)^(1+α)) →
    ∃ A : ℝ,0<A ∧ ∀ (N : ℕ) (z : ℕ → E) (τ : ℕ → ℝ),
      (∀ k,z (k+1)=F (N+k) (z k)) →
      Tendsto (fun k ↦ ‖z k-γ (τ k)‖) atTop (𝓝 0) →
      ∀ᶠ k in atTop, ‖z (k+1)-z k‖ ≤ A/((N+k:ℕ):ℝ)

end KrylovTheorems
