module
public import Mathlib

@[expose] public section
open Set Filter
open scoped Topology

namespace KrylovTheorems

/-- Shadowing at logarithmic times. The index `k` represents restart `N + k`.
The estimate for successive increments applies to the same orbit as the
prescribed phase, the approximation rate, and the observable limits. -/
def PrescribedPhaseShadowing : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (G : E → E) (γ : ℝ → E) (T α : ℝ) (F : ℕ → E → E),
    IsOpen U → ContDiffOn ℝ 3 G U → 0 < T → Function.Periodic γ T →
    (∀ t, γ t ∈ U ∧ HasDerivAt γ (G (γ t)) t) → 0 < α →
    (∃ M : ℝ, 0 ≤ M ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      ContDiffOn ℝ 1 (F n) U ∧ ∀ x ∈ U,
        ‖F n x - (x + (n : ℝ)⁻¹ • G x)‖ ≤ M / (n : ℝ) ^ (1 + α) ∧
        ‖fderiv ℝ (F n) x - (1 + (n : ℝ)⁻¹ • fderiv ℝ G x)‖ ≤ M / (n : ℝ) ^ (1 + α)) →
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∀ φ : ℝ, ∃ z : ℕ → E,
      (∀ k : ℕ, z k ∈ U ∧ z (k+1) = F (N+k) (z k) ∧
        ‖z k - γ (Real.log (((N+k : ℕ) : ℝ) / N) + φ)‖ ≤ C * ((N+k : ℕ) : ℝ) ^ (-η)) ∧
      {x | ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (z ∘ i) atTop (𝓝 x)} = γ '' Icc 0 T ∧
      (∃ A : ℝ, 0 < A ∧ ∀ᶠ k in atTop, ‖z (k+1) - z k‖ ≤ A / ((N+k : ℕ) : ℝ)) ∧
      ∀ (Y : Type) [MetricSpace Y] (Ψ : E → Y) (Ψn : ℕ → E → Y),
        ContinuousOn Ψ U → TendstoUniformlyOn Ψn Ψ atTop U →
        {y | ∃ i : ℕ → ℕ, StrictMono i ∧
          Tendsto (fun j ↦ Ψn (N+i j) (z (i j))) atTop (𝓝 y)} = Ψ '' (γ '' Icc 0 T) ∧
        ((∃ y, Tendsto (fun k ↦ Ψn (N+k) (z k)) atTop (𝓝 y)) ↔
          ∀ s t : ℝ, Ψ (γ s) = Ψ (γ t))

/-- A continuous observable that varies along a periodic orbit takes all values
in a nondegenerate closed interval on one period. -/
def NonconstantObservableInterval : Prop :=
  ∀ (E : Type) [MetricSpace E] (γ : ℝ → E) (T : ℝ) (Ψ : E → ℝ),
    0 < T → Function.Periodic γ T → Continuous γ → ContinuousOn Ψ (range γ) →
    (∃ s t, Ψ (γ s) ≠ Ψ (γ t)) →
    ∃ a b : ℝ, a < b ∧ Ψ '' (γ '' Icc 0 T) = Icc a b

end KrylovTheorems
