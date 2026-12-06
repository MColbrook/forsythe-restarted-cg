module

public import ProofProject.HarmonicMeshTime

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

/-- Every phase value of the profile is an accumulation value of the
coordinate sampled on the harmonic mesh, with a vanishing error.
With a positive starting index N in the supplement, its time at N+k equals harmonicMeshTime (N-1) k. -/
def HarmonicPhaseAccumulation : Prop :=
  ∀ (N : ℕ) (coordinate profile : ℕ → ℝ) (p : ℝ → ℝ) (T : ℝ),
    0 < T → Continuous p → Function.Periodic p T →
    (∀ k, profile k = p (ProofProject.harmonicMeshTime N k)) →
    Tendsto (fun k ↦ coordinate k - profile k) atTop (𝓝 0) →
    ∀ φ : ℝ, ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (coordinate ∘ k) atTop (𝓝 (p φ))

end ForsytheCG
