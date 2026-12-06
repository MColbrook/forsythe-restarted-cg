module

public import RestartedCG.FiveNodeActualExclusionStatement
public import RestartedCG.AffineReflectionDualOrbitStatement

@[expose] public section


open Polynomial Filter Set
open scoped Topology

namespace RestartedCG

/-- The reflected exclusion when the exterior nodes lie to the right
of the root of the linear factor of the limiting product. -/
def FiveNodeReflectedActualExclusion : Prop :=
  ∀ (J A : Finset ℝ) (_c α l u g h M β : ℝ) (Pe Po : ℝ[X]) (P K : ℕ → ℝ[X])
    (w ν : ℕ → ℝ → ℝ) (H : ℕ → ℝ),
    let X := J ∪ A
    let D := Lagrange.nodal J id
    let DX := Lagrange.nodal X id
    let Q := Pe * Po
    let q := fun k ↦ P k * P (k+1)
    let d := A.card + 1
    Disjoint J A → J.card = 5 → l ∈ J → u ∈ J → g ∈ A → 0 < h → 0 ≤ M →
    α < β → β ≤ l → (∀ x ∈ A, β ≤ x) →
    Q - C h = D * (Polynomial.X - C α) → (∀ x ∈ A, Q.eval x = -h) →
    0 < Pe.eval α → 0 < Po.eval α →
    (∀ b : Bool, let F := if b then Pe else Po;
      F.eval l * D.derivative.eval l ≤ 0 ∧ 0 ≤ F.eval u * D.derivative.eval u) →
    (∀ n, (P n).natDegree ≤ 3) → Pe.natDegree ≤ 3 → Po.natDegree ≤ 3 →
    tendstoPolynomialCoefficients (fun n ↦ P (2*n)) Pe →
    tendstoPolynomialCoefficients (fun n ↦ P (2*n+1)) Po →
    tendstoPolynomialCoefficients q Q → Tendsto H atTop (𝓝 h) → (∀ n, 0 < H n ∧ H n ≤ h) →
    (∀ᶠ k in atTop, (q k - Q).natDegree ≤ 5 ∧ ∀ i, |(q k - Q).coeff i| ≤ M * (h - H k)) →
    (∀ n, IsMonicOfDegree (K n) d) → (∀ n x, x ∈ X → 0 < w n x ∧ w n x ≤ 1) →
    (∀ n x, x ∈ X → 0 < ν n x) →
    (∀ (n : ℕ) (p : ℝ[X]), p.natDegree < d → ForsytheCG.finiteMoment X (ν n) (K n * p) = 0) →
    (∀ n x, x ∈ X → w n x * (P n).eval x = H n * (K n).eval x / DX.derivative.eval x) →
    (∀ n x, x ∈ X → ν n x * (K n).eval x = (P n).eval x / (H n * DX.derivative.eval x)) →
    (∀ n x, x ∈ X → w (n+1) x = w n x * (P n).eval x ^ 2 / H n) →
    (∀ n x, x ∈ X → (K (n+1)).eval x = (q n).eval x * (K n).eval x / H (n+1)) →
    (∀ n x, x ∈ X → ν (n+2) x * (K (n+1)).eval x ^ 2 =
      H n / H (n+1) * (ν n x * (K n).eval x ^ 2)) →
    (∀ x ∈ A, Tendsto (fun n ↦ w n x) atTop (𝓝 0)) →
    ∀ (φ : ℕ → ℕ) (v : ℝ → ℝ), StrictMono φ →
      (∀ x ∈ J, Tendsto (fun n ↦ w (φ n) x) atTop (𝓝 (v x)) ∧ 0 < v x) → False

end RestartedCG
