module

public import Mathlib

@[expose] public section


open Filter Set
open scoped BigOperators NNReal Topology

namespace ForsytheCG

/-- Shadow the normalised restricted weights near a compact set of fixed
points with cube-zero return defects in the derivative. The inverse
branches and block length are chosen by the theorem. -/
def CompactRestrictedWeightShadow.{u} : Prop :=
  ∀ (ι : Type u) [Fintype ι] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] (G : E → E) (w : E → ι → ℝ) (x : ℕ → E)
    (P : Set E) (A : E → E →L[ℝ] E) (L K : NNReal) (C θ : ℝ),
    IsCompact P → (∀ U, IsOpen U → P ⊆ U → ∀ᶠ n in atTop, x n ∈ U) →
    (∀ p ∈ P, G p = p ∧ HasStrictFDerivAt G (1 + A p) p ∧ (A p) ^ 3 = 0) →
    LipschitzWith L G → (∀ i, LipschitzWith K (fun z ↦ w z i)) →
    (∀ z, (∑ i, w z i) = 1) → (∀ n i, 0 < w (x n) i) →
    (∀ i, Tendsto (fun n ↦ w (x (n + 1)) i / w (x n) i) atTop (𝓝 1)) →
    0 ≤ C → 0 < θ → θ < 1 →
    (∀ n, dist (G (x n)) (x (n + 1)) ≤ C * θ ^ n) →
    ∃ (z : E) (N : ℕ) (B : ℝ), 0 ≤ B ∧
      (∀ n, dist ((G^[n]) z) (x (N + n)) ≤ B * θ ^ n) ∧
      (∀ n, (∑ i, w ((G^[n]) z) i) = 1 ∧ ∀ i, 0 < w ((G^[n]) z) i) ∧
      (∀ p : ι → ℝ,
        (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ w (x (φ k))) atTop (𝓝 p)) ↔
        (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ w ((G^[φ k]) z)) atTop (𝓝 p)))

end ForsytheCG
