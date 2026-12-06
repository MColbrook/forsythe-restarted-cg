module

public import RestartedCG.FiveNodeExtremeGapSelectionStatement
public import RestartedCG.FiveNodeCommonCoreGeometryStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- With no exterior nodes on the extremal side of the missing core
gap, the appropriate extreme root converges and determines both
parity limits of the primal weights. -/
def FiveNodeGoodExteriorConvergence : Prop :=
  ∀ (J A : Finset ℝ) (l r h : ℝ) (exteriorRight : Bool)
    (Pe Po : ℝ[X]) (P K : ℕ → ℝ[X]) (w ν : ℕ → ℝ → ℝ) (H : ℕ → ℝ),
    let S := J ∪ A
    let D := Lagrange.nodal J id
    let DX := Lagrange.nodal S id
    let d := A.card + 1
    Disjoint J A → J.card = 5 → l ∈ J → r ∈ J → l < r →
    (∀ x ∈ S, x ≤ l ∨ r ≤ x) →
    (∀ g ∈ A, if exteriorRight then r < g else g < l) →
    0 < h → (∀ n, 0 < H n) → Tendsto H atTop (𝓝 h) →
    (∀ x ∈ J, Pe.eval x * Po.eval x = h) →
    (∀ F : ℝ[X], F = Pe ∨ F = Po →
      F.eval l * D.derivative.eval l < 0 ∧ 0 < F.eval r * D.derivative.eval r) →
    (∀ n, IsMonicOfDegree (K n) d) →
    (∀ n x, x ∈ S → 0 < w n x ∧ w n x ≤ 1) →
    (∀ n x, x ∈ S → 0 < ν n x) →
    (∀ n (q : ℝ[X]), q.natDegree < d → (∑ x ∈ S, ν n x * (K n * q).eval x) = 0) →
    (∀ n x, x ∈ S → w n x * (P n).eval x = H n * (K n).eval x / DX.derivative.eval x) →
    (∀ n x, x ∈ S → w (n + 1) x = w n x * (P n).eval x ^ 2 / H n) →
    (∀ n x, x ∈ S → (K (n + 1)).eval x =
      (P n * P (n + 1)).eval x * (K n).eval x / H (n + 1)) →
    (∀ n x, x ∈ S → ν (n + 2) x * ((K (n + 1)).eval x) ^ 2 =
      H n / H (n + 1) * (ν n x * ((K n).eval x) ^ 2)) →
    (∀ x ∈ S, Tendsto (fun n ↦ (P (2 * n)).eval x) atTop (𝓝 (Pe.eval x))) →
    (∀ x ∈ S, Tendsto (fun n ↦ (P (2 * n + 1)).eval x) atTop (𝓝 (Po.eval x))) →
    (∀ x ∈ A, Tendsto (fun n ↦ w n x) atTop (𝓝 0)) →
    ∃ (θ : ℝ) (we wo : ℝ → ℝ),
      θ ∈ Set.Icc l r ∧ (if exteriorRight then l < θ else θ < r) ∧
      (∃ (N : ℕ) (a : ℕ → ℝ),
        (∀ n, a n ∈ Set.Ioo l r ∧ (K (N + n)).IsRoot (a n) ∧
          ∀ x, (K (N + n)).IsRoot x → if exteriorRight then a n ≤ x else x ≤ a n) ∧
        Tendsto a atTop (𝓝 θ)) ∧
      (∀ z, Tendsto (fun n ↦ (K n).eval z) atTop
        (𝓝 ((Lagrange.nodal A id * (X - C θ)).eval z))) ∧
      (∀ x ∈ S, Tendsto (fun n ↦ w (2 * n) x) atTop (𝓝 (we x)) ∧
        Tendsto (fun n ↦ w (2 * n + 1) x) atTop (𝓝 (wo x))) ∧
      (∀ x ∈ J, we x = h * (x - θ) / (D.derivative.eval x * Pe.eval x) ∧
        wo x = h * (x - θ) / (D.derivative.eval x * Po.eval x)) ∧
      (∀ x ∈ A, we x = 0 ∧ wo x = 0)

end RestartedCG
