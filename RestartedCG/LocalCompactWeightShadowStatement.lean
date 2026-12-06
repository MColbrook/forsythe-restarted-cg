module

public import Mathlib

@[expose] public section


open Filter Set
open scoped BigOperators NNReal Topology

namespace RestartedCG

/-- Apply compact shadowing to a return map which is smooth near the
compact limit set. The resulting orbit follows the original return map. -/
def LocalCompactWeightShadow.{u,v} : Prop :=
  ∀ (ι : Type u) [Fintype ι] (κ : Type v) [Fintype κ] [Nonempty κ]
    (G : (κ → ℝ) → κ → ℝ) (w : (κ → ℝ) → ι → ℝ) (x : ℕ → κ → ℝ)
    (P U₀ : Set (κ → ℝ)) (K : NNReal) (C θ : ℝ),
    IsCompact P → IsOpen U₀ → P ⊆ U₀ → (∀ U, IsOpen U → P ⊆ U → ∀ᶠ n in atTop, x n ∈ U) →
    (∀ p ∈ P, ContDiffAt ℝ 1 G p ∧ G p = p ∧ (fderiv ℝ G p - 1) ^ 3 = 0) →
    (∀ i, LipschitzWith K (fun v ↦ w v i)) →
    (∀ v, (∑ i, w v i) = 1) → (∀ n i, 0 < w (x n) i) →
    (∀ i, Tendsto (fun n ↦ w (x (n + 1)) i / w (x n) i) atTop (𝓝 1)) →
    0 ≤ C → 0 < θ → θ < 1 →
    (∀ n, dist (G (x n)) (x (n + 1)) ≤ C * θ ^ n) →
    ∃ (z : κ → ℝ) (N : ℕ) (B : ℝ), 0 ≤ B ∧
      (∀ n, dist ((G^[n]) z) (x (N + n)) ≤ B * θ ^ n) ∧
      (∀ n, (∑ i, w ((G^[n]) z) i) = 1 ∧ ∀ i, 0 < w ((G^[n]) z) i) ∧ (∀ n, (G^[n]) z ∈ U₀)

end RestartedCG
