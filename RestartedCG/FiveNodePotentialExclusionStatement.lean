module

public import RestartedCG.FiveNodePotentialErrorStatement
public import RestartedCG.FiveNodeTestIntervalStatement

@[expose] public section


open Polynomial Filter Set
open scoped Topology

namespace RestartedCG

/-- Exclusion of the five-node cluster point by the logarithmic
potential. The local test inequality is uniform in the test point. -/
def FiveNodePotentialExclusion : Prop :=
  ∀ (X J : Finset ℝ) (α g h M r : ℝ) (Q : ℝ[X]) (q K : ℕ → ℝ[X]) (H : ℕ → ℝ),
    let D := Lagrange.nodal J id
    J.card = 5 → 0 < h → 0 ≤ M → 0 < r → 0 ≤ D.eval g → Q.eval g = -h →
    (∀ x ∈ insert α J, Q.eval x = h) → (α ∈ J → Q.derivative.eval α = 0) →
    Tendsto H atTop (𝓝 h) →
    (∀ᶠ k in atTop, 0 < H k ∧ H k ≤ h ∧ (q k - Q).natDegree ≤ 5 ∧
      ∀ i : ℕ, |(q k - Q).coeff i| ≤ M * (h - H k)) →
    (∀ᶠ k in atTop, ∀ x ∈ insert g (insert α J), (q k).eval x ≠ 0 ∧ (K k).eval x ≠ 0) →
    (∀ᶠ k in atTop, ∀ x ∈ insert g J,
      (K (k+1)).eval x = (q k).eval x * (K k).eval x / H (k+1)) →
    (∀ᶠ k in atTop, ∀ z ∈ Metric.ball α r, z ∉ X →
      Q.eval z ≠ 0 ∧ (q k).eval z ≠ 0 ∧ (K k).eval z ≠ 0 ∧ (K (k+1)).eval z ≠ 0 ∧
      Real.log (h * ((q k).eval z * (K k).eval z / (H (k+1) * (K (k+1)).eval z)) / Q.eval z) /
        D.eval z ≤ 0) →
    (∀ k, (K k).natDegree ≤ X.card) →
    ∀ (φ : ℕ → ℕ) (Klim : ℝ[X]), StrictMono φ → Klim.natDegree ≤ X.card →
      tendstoPolynomialCoefficients (K ∘ φ) Klim → Klim.IsRoot g →
      (∀ x ∈ insert α J, Klim.eval x ≠ 0) → False

end RestartedCG
