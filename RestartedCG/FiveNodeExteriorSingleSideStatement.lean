module

public import RestartedCG.LogCancellationStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- In the five-node case the one-dimensional hull condition places
all persistent exterior nodes on the same side of the residual root. -/
def FiveNodeExteriorSingleSide : Prop :=
  ∀ (J A : Finset ℝ) (α h M : ℝ) (Pe Po : ℝ[X]) (P : ℕ → ℝ[X])
    (H : ℕ → ℝ) (w : ℕ → ℝ → ℝ),
    let S := J ∪ A
    let D := Lagrange.nodal J id
    let Q := Pe * Po
    let q := fun n ↦ P n * P (n + 1)
    Disjoint J A → J.card = 5 → 0 < h → 0 ≤ M →
    Q - C h = D * (X - C α) → (∀ g ∈ A, Q.eval g = -h) →
    (∀ n, 0 < H n ∧ H n ≤ h) → Tendsto H atTop (𝓝 h) →
    (∀ n x, x ∈ S → 0 < w n x ∧ w n x ≤ 1) →
    (∀ n x, x ∈ S → w (n + 1) x = w n x * (P n).eval x ^ 2 / H n) →
    (∀ n, (q n - Q).natDegree < 6) →
    (∀ n x, x ∈ S → |(q n - Q).eval x| ≤ M * (h - H n)) →
    (∀ g ∈ A, Tendsto (fun n ↦ w n g) atTop (𝓝 0)) →
    ∀ (φ : ℕ → ℕ) (v : ℝ → ℝ), StrictMono φ →
      (∀ x ∈ J, Tendsto (fun n ↦ w (φ n) x) atTop (𝓝 (v x)) ∧ 0 < v x) →
      (∀ g ∈ A, g < α) ∨ (∀ g ∈ A, α < g)

end RestartedCG
