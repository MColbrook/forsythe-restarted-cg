module

public import RestartedCG.FiniteDualPointwiseCommonSubsequenceLimitsStatement
public import RestartedCG.RootPairConvergenceStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- If no limiting measure has all five core weights positive, every
parity has a limit determined by its four surviving core nodes. -/
def FiveNodeFiniteClusterConvergence : Prop :=
  ∀ (J A : Finset ℝ) (w : ℕ → ℝ → ℝ) (P K : ℕ → ℝ[X])
    (Pe Po : ℝ[X]) (H : ℕ → ℝ) (h : ℝ),
    let S := J ∪ A
    let DX := Lagrange.nodal S id
    Disjoint J A → J.card = 5 → 0 < h → (∀ n, 0 < H n) →
    (∀ n, IsMonicOfDegree (K n) (A.card + 1)) →
    (∀ n x, x ∈ S → 0 < w n x ∧ w n x ≤ 1) →
    (∀ n x, x ∈ S → w n x * (P n).eval x = H n * (K n).eval x / DX.derivative.eval x) →
    (∀ n x, x ∈ S → w (n + 1) x = w n x * (P n).eval x ^ 2 / H n) →
    Tendsto H atTop (𝓝 h) →
    (∀ x ∈ S, Tendsto (fun n ↦ (P (2 * n)).eval x) atTop (𝓝 (Pe.eval x))) →
    (∀ x ∈ S, Tendsto (fun n ↦ (P (2 * n + 1)).eval x) atTop (𝓝 (Po.eval x))) →
    (∀ x ∈ A, Tendsto (fun n ↦ w n x) atTop (𝓝 0)) →
    (∀ x ∈ J, Pe.eval x * Po.eval x = h) →
    (∀ (φ : ℕ → ℕ) (v : ℝ → ℝ), StrictMono φ →
      (∀ x ∈ J, Tendsto (fun n ↦ w (φ n) x) atTop (𝓝 (v x)) ∧ 0 < v x) → False) →
    ∀ p ≤ 1, ∃ (z : ℝ) (u : ℝ → ℝ),
      let F := if p = 0 then Pe else Po
      z ∈ J ∧ u z = 0 ∧
      (∀ x ∈ S, Tendsto (fun n ↦ w (2 * n + p) x) atTop (𝓝 (u x))) ∧
      (∀ x ∈ J.erase z, 0 < u x ∧
        u x = h / ((Lagrange.nodal (J.erase z) id).derivative.eval x * F.eval x)) ∧
      (∀ x ∈ A, u x = 0)

end RestartedCG
