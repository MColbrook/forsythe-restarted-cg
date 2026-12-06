module

public import RestartedCG.RayleighStatement

@[expose] public section


open Polynomial Filter
open scoped BigOperators Topology

namespace ForsytheCG

set_option linter.unusedVariables false in
/-- Limit of the largest root of the dual orthogonal polynomial on an eventual fixed gap. -/
def RightExtremeRootLimitForDualOrbit : Prop :=
  ∀
    (X : Finset ℝ) (S : ℕ → Finset ℝ) (K : ℕ → ℝ[X]) (ν : ℕ → ℝ → ℝ)
    (a C : ℕ → ℝ) (d : ℕ) (left α R : ℝ)
    (hgap : ∀ x ∈ X, x ≤ left ∨ α ≤ x) (hα : α ∈ X)
    (hinside : ∀ n, left < a n ∧ a n < α)
    (hmax : ∀ n, a n ∈ S n ∧ ∀ x ∈ S n, x ≤ a n)
    (hroots : ∀ n x, x ∈ S n → (K n).eval x = 0)
    (hcard : ∀ n, (S n).card = d)
    (hmonic : ∀ n, (K n).Monic) (hdegree : ∀ n, (K n).natDegree = d)
    (hFactor : ∀ n, K n = ∏ x ∈ S n, (Polynomial.X - Polynomial.C x))
    (hboundedRoots : ∀ n x, x ∈ S n → |x| ≤ R)
    (hν : ∀ n x, x ∈ X → 0 < ν n x)
    (hnonzero : ∀ n x, x ∈ X → (K n).eval x ≠ 0)
    (hortho : ∀ n (q : ℝ[X]), q.natDegree < d → finiteMoment X (ν n) (K n * q) = 0)
    (hC : ∀ n, 0 < C n)
    (htransport : ∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval x) ^ 2 = C n * (ν n x * ((K n).eval x) ^ 2))
    (hlimit : Tendsto (fun n ↦ (K (n + 1)).eval α / (K n).eval α) atTop (𝓝 1)),
    Antitone a ∧ ∃ l : ℝ, l < α ∧ Tendsto a atTop (𝓝 l)

set_option linter.unusedVariables false in
/-- Limit of the smallest root of the dual orthogonal polynomial on an eventual fixed gap. -/
def LeftExtremeRootLimitForDualOrbit : Prop :=
  ∀
    (X : Finset ℝ) (S : ℕ → Finset ℝ) (K : ℕ → ℝ[X]) (ν : ℕ → ℝ → ℝ)
    (a C : ℕ → ℝ) (d : ℕ) (α right R : ℝ)
    (hgap : ∀ x ∈ X, x ≤ α ∨ right ≤ x) (hα : α ∈ X)
    (hinside : ∀ n, α < a n ∧ a n < right)
    (hmin : ∀ n, a n ∈ S n ∧ ∀ x ∈ S n, a n ≤ x)
    (hroots : ∀ n x, x ∈ S n → (K n).eval x = 0)
    (hcard : ∀ n, (S n).card = d)
    (hFactor : ∀ n, K n = ∏ x ∈ S n, (Polynomial.X - Polynomial.C x))
    (hboundedRoots : ∀ n x, x ∈ S n → |x| ≤ R)
    (hν : ∀ n x, x ∈ X → 0 < ν n x)
    (hnonzero : ∀ n x, x ∈ X → (K n).eval x ≠ 0)
    (hortho : ∀ n (q : ℝ[X]), q.natDegree < d → finiteMoment X (ν n) (K n * q) = 0)
    (hC : ∀ n, 0 < C n)
    (htransport : ∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval x) ^ 2 = C n * (ν n x * ((K n).eval x) ^ 2))
    (hlimit : Tendsto (fun n ↦ (K (n + 1)).eval α / (K n).eval α) atTop (𝓝 1)),
    Monotone a ∧ ∃ l : ℝ, α < l ∧ Tendsto a atTop (𝓝 l)

end ForsytheCG
