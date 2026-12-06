module

public import RestartedCG.FiniteDualPointwiseCommonSubsequenceLimitsStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- A full-positive core limit makes the limiting cubics orthogonal
against positive core weights in both phases. -/
def FiveNodeFullCorePhases : Prop :=
  ∀ (J A : Finset ℝ) (w : ℕ → ℝ → ℝ) (P K : ℕ → ℝ[X]) (Pe Po : ℝ[X])
    (H : ℕ → ℝ) (h : ℝ),
    let S := J ∪ A
    let DX := Lagrange.nodal S id
    Disjoint J A → J.card = 5 → 0 < h → (∀ n, 0 < H n) → Tendsto H atTop (𝓝 h) →
    (∀ n, IsMonicOfDegree (K n) (A.card + 1)) →
    (∀ n x, x ∈ S → 0 < w n x ∧ w n x ≤ 1) →
    (∀ n (q : ℝ[X]), q.natDegree < 3 → (∑ x ∈ S, w n x * (P n * q).eval x) = 0) →
    (∀ n x, x ∈ S → w n x * (P n).eval x = H n * (K n).eval x / DX.derivative.eval x) →
    (∀ n x, x ∈ S → w (n + 1) x = w n x * (P n).eval x ^ 2 / H n) →
    (∀ x ∈ S, Tendsto (fun n ↦ (P (2 * n)).eval x) atTop (𝓝 (Pe.eval x))) →
    (∀ x ∈ S, Tendsto (fun n ↦ (P (2 * n + 1)).eval x) atTop (𝓝 (Po.eval x))) →
    (∀ x ∈ A, Tendsto (fun n ↦ w n x) atTop (𝓝 0)) →
    (∀ x ∈ J, Pe.eval x * Po.eval x = h) →
    ∀ (φ : ℕ → ℕ) (v : ℝ → ℝ), StrictMono φ →
    (∀ x ∈ J, Tendsto (fun n ↦ w (φ n) x) atTop (𝓝 (v x)) ∧ 0 < v x) →
    ∃ ue uo : ℝ → ℝ,
      (∀ x ∈ J, 0 < ue x ∧ 0 < uo x) ∧
      (∀ q : ℝ[X], q.natDegree < 3 → (∑ x ∈ J, ue x * (Pe * q).eval x) = 0) ∧
      (∀ q : ℝ[X], q.natDegree < 3 → (∑ x ∈ J, uo x * (Po * q).eval x) = 0)

end RestartedCG
