module

public import RestartedCG.SixNodeCubicFactorStatement
public import RestartedCG.FiniteDualPointwiseCommonSubsequenceLimitsStatement
public import RestartedCG.FiniteExteriorWindowsStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- The roots used in the six-node argument are selected directly
from the finite spectral orbit. This includes exterior convergence
and vanishing increments at adjacent restarts in the two middle gaps. -/
def SixNodeDualRootFromOrbit : Prop :=
  ∀ (e : Fin 6 → ℝ) (A : Finset ℝ) (w : ℕ → ℝ → ℝ) (P K : ℕ → ℝ[X])
    (Pe Po : ℝ[X]) (H : ℕ → ℝ) (h : ℝ),
    let J := Finset.univ.image e
    let S := J ∪ A
    let D := Lagrange.nodal J id
    let DX := Lagrange.nodal S id
    StrictMono e → Disjoint J A → 0 < h → Pe * Po - C h = D →
    (∀ g ∈ A, D.eval g = -2 * h) →
    (∀ p : ℝ[X], p = Pe ∨ p = Po → IsMonicOfDegree p 3 ∧ ∃ (T : Finset ℝ) (u : ℝ → ℝ),
      T ⊆ J ∧ 3 < T.card ∧ (∀ x ∈ T, 0 < u x) ∧
      (∀ q : ℝ[X], q.natDegree < 3 → (∑ x ∈ T, u x * (p * q).eval x) = 0)) →
    (∀ n, 0 < H n ∧ IsMonicOfDegree (K n) (A.card + 2)) →
    (∀ n x, x ∈ S → 0 < w n x ∧ w n x ≤ 1) →
    (∀ n x, x ∈ S → w n x * (P n).eval x = H n * (K n).eval x / DX.derivative.eval x) →
    (∀ n x, x ∈ S → w (n + 1) x = w n x * (P n).eval x ^ 2 / H n) →
    Tendsto H atTop (𝓝 h) →
    (∀ x ∈ S, Tendsto (fun n ↦ (P (2 * n)).eval x) atTop (𝓝 (Pe.eval x))) →
    (∀ x ∈ S, Tendsto (fun n ↦ (P (2 * n + 1)).eval x) atTop (𝓝 (Po.eval x))) →
    (∀ g ∈ A, Tendsto (fun n ↦ w n g) atTop (𝓝 0)) →
    ∃ (N : ℕ) (l r : ℝ → ℝ) (t : ℕ → (Fin 2 ⊕ ↥A) → ℝ),
      let L : Fin 2 ⊕ ↥A → ℝ := Sum.elim (fun i ↦ if i = 0 then e 1 else e 3) (fun g ↦ l g)
      let U : Fin 2 ⊕ ↥A → ℝ := Sum.elim (fun i ↦ if i = 0 then e 2 else e 4) (fun g ↦ r g)
      (∀ n i, t n i ∈ Set.Ioo (L i) (U i) ∧ (K (N + n)).IsRoot (t n i)) ∧
      (∀ n, K (N + n) = ∏ i, (X - C (t n i))) ∧
      (∀ n i x, x ∈ Set.Ioo (L i) (U i) → ((K (N + n)).IsRoot x ↔ x = t n i)) ∧
      (∀ g : ↥A, Tendsto (fun n ↦ t n (Sum.inr g)) atTop (𝓝 (g : ℝ))) ∧
      (∀ i : Fin 2, Tendsto (fun n ↦ t (n + 1) (Sum.inl i) - t n (Sum.inl i)) atTop (𝓝 0))

end RestartedCG
