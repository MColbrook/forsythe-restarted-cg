module

public import Mathlib

@[expose] public section


open Polynomial Filter Set
open scoped Topology

namespace RestartedCG

/-- Coefficientwise convergence of a bounded-degree polynomial sequence. -/
def tendstoPolynomialCoefficients (P : ℕ → ℝ[X]) (Q : ℝ[X]) : Prop :=
  ∀ i, Tendsto (fun n ↦ (P n).coeff i) atTop (𝓝 (Q.coeff i))

/-- The common test interval for the five-node variational argument.
The roots of the dual polynomials remain in a fixed interval, and every
subsequence has a coefficientwise limit whose roots lie strictly to the left. -/
def FiveNodeTestInterval : Prop :=
  ∀ (s d : ℕ) (α β R : ℝ) (P K : ℕ → ℝ[X]) (Pe Po : ℝ[X]),
    β < α → Pe.eval α < 0 → Po.eval α < 0 →
    (∀ k, (P k).natDegree ≤ s) → Pe.natDegree ≤ s → Po.natDegree ≤ s →
    tendstoPolynomialCoefficients (fun n ↦ P (2*n)) Pe →
    tendstoPolynomialCoefficients (fun n ↦ P (2*n+1)) Po →
    (∀ k, (K k).natDegree ≤ d) →
    (∀ k x, IsRoot (K k) x → x ≤ R) →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (Kb : ℝ[X]), StrictMono ψ ∧
      Kb.natDegree ≤ d ∧ tendstoPolynomialCoefficients (fun n ↦ K (φ (ψ n))) Kb ∧
      ∀ x, IsRoot Kb x → x ≤ β) →
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ∀ z ∈ Metric.ball α r,
      (P k).eval z < 0 ∧ ∀ x, IsRoot (K k) x → x < z

end RestartedCG
