module

public import RestartedCG.BlockTrackingStatement

@[expose] public section


open Filter
open scoped BigOperators Topology

namespace ForsytheCG

/-- Exact shadowing of the restricted, normalised even weights. The chart takes values in the
affine hyperplane of unit total mass. The return map, its defect, and the inverse branches are
inputs. The forward Lipschitz bounds compare points to the prescribed centres. -/
def RestrictedWeightShadow.{u} : Prop :=
  ∀ (ι : Type u) [Fintype ι] (E : Type) [MetricSpace E] [ProperSpace E]
    (G : E → E) (w : E → ι → ℝ) (x : ℕ → E) (inv : ℕ → E → E)
    (l : ℕ) (L C M K θ : ℝ),
    Continuous G → 0 < l → 0 ≤ L → 0 ≤ C → 0 ≤ M → 0 ≤ K →
    0 < θ → θ < 1 → M * θ ^ l < 1 →
    (∀ z, (∑ i, w z i) = 1) →
    (∀ z z' i, |w z i - w z' i| ≤ K * dist z z') →
    (∀ n i, 0 < w (x n) i) →
    (∀ i, Tendsto (fun n ↦ w (x (n + 1)) i / w (x n) i) atTop (𝓝 1)) →
    (∀ n z, dist (G z) (G (x n)) ≤ L * dist z (x n)) →
    (∀ n, dist (G (x n)) (x (n + 1)) ≤ C * θ ^ n) →
    let F := G^[l]
    let ρ := θ ^ l
    let Cₗ := C * blockErrorGrowth L l
    let A := M * Cₗ / (1 - M * ρ)
    (∀ j z, dist z (x ((j + 1) * l)) ≤ A * ρ ^ (j + 1) →
      F (inv j z) = z ∧ dist (inv j z) (x (j * l)) ≤ M * dist z (F (x (j * l)))) →
    ∃ (z : E) (N : ℕ) (B : ℝ), 0 ≤ B ∧
      (∀ n, dist ((G^[n]) z) (x (N + n)) ≤ B * θ ^ n) ∧
      (∀ n, (∑ i, w ((G^[n]) z) i) = 1 ∧ ∀ i, 0 < w ((G^[n]) z) i) ∧
      (∀ p : ι → ℝ,
        (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ w (x (φ k))) atTop (𝓝 p)) ↔
        (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ w ((G^[φ k]) z)) atTop (𝓝 p)))

end ForsytheCG
