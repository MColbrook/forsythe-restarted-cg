module

public import RestartedCG.FiveNodeVariationalStatement
public import RestartedCG.FiveNodeRatioLimitStatement
public import RestartedCG.FiveNodeTestIntervalStatement

@[expose] public section


open Polynomial Filter Set
open scoped Topology

namespace ForsytheCG

/-- The positive ratio of two consecutive primal and dual evaluations. -/
noncomputable def fiveNodeReturnRatio (P K : ℕ → ℝ[X]) (H : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (P n).eval z * (P (n+1)).eval z * (K n).eval z / (H (n+1) * (K (n+1)).eval z)

/-- The comparison of the two-restart variational minima gives the
logarithmic inequality simultaneously for all eligible test points. -/
def FiveNodeUniformLogSign : Prop :=
  ∀ (X J : Finset ℝ) (U : Set ℝ) (P K : ℕ → ℝ[X]) (ν : ℕ → ℝ → ℝ)
    (H : ℕ → ℝ) (Q : ℝ[X]) (h : ℝ) (d N : ℕ),
    let D := Lagrange.nodal J id
    let DX := Lagrange.nodal X id
    0 < d → 0 < h → Tendsto H atTop (𝓝 h) → (∀ n, 0 < H n) →
    (∀ n, (P n).degree < X.card) →
    (∀ n, IsMonicOfDegree (K n) d ∧ (K n).Splits ∧ (K n).roots.Nodup) →
    (∀ n x, x ∈ X → 0 ≤ ν n x) →
    (∀ (n : ℕ) (p : ℝ[X]), p.natDegree < d → finiteMoment X (ν n) (K n * p) = 0) →
    (∀ n x, x ∈ X → ν n x * (K n).eval x = (P n).eval x / (H n * DX.derivative.eval x)) →
    (∀ n x, x ∈ X → ν (n+2) x * (K (n+1)).eval x ^ 2 =
      (H n / H (n+1)) * (ν n x * (K n).eval x ^ 2)) →
    (∀ z ∈ U, z ∉ X ∧ Q.eval z > 0 ∧ 0 < DX.eval z * D.eval z) →
    (∀ n ≥ N, ∀ z ∈ U, (P n).eval z < 0 ∧ ∀ x, (K n).IsRoot x → x < z) →
    (∀ z ∈ U, Tendsto (fun n ↦ (P n).eval z * (P (n+1)).eval z) atTop (𝓝 (Q.eval z))) →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (R : ℝ[X]), StrictMono ψ ∧
      R.natDegree ≤ d ∧ (∀ z ∈ U, R.eval z ≠ 0) ∧
      RestartedCG.tendstoPolynomialCoefficients (fun n ↦ K (φ (ψ n))) R ∧
      RestartedCG.tendstoPolynomialCoefficients (fun n ↦ K (φ (ψ n)+1)) R) →
    ∀ n ≥ N, ∀ z ∈ U, Real.log (h * fiveNodeReturnRatio P K H n z / Q.eval z) / D.eval z ≤ 0

end ForsytheCG
