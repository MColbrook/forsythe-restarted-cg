module

public import RestartedCG.RayleighOrbitStatement
public import RestartedCG.FiniteOrthogonalSimpleRealRootsStatement

@[expose] public section


open Filter Polynomial
open scoped BigOperators Topology

namespace RestartedCG

/-- Apply the extreme-root comparison on an eventual open gap using
only the finite orthogonality and the selected root. -/
def DualExtremeLimitOnTail : Prop :=
  ∀ (X : Finset ℝ) (K : ℕ → ℝ[X]) (ν : ℕ → ℝ → ℝ) (C a : ℕ → ℝ)
    (d : ℕ) (l r : ℝ) (right : Bool),
    d < X.card → l ∈ X → r ∈ X → (∀ x ∈ X, x ≤ l ∨ r ≤ x) →
    (∀ n, IsMonicOfDegree (K n) d) → (∀ n x, x ∈ X → 0 < ν n x) →
    (∀ n x, x ∈ X → (K n).eval x ≠ 0) →
    (∀ n (q : ℝ[X]), q.natDegree < d → ForsytheCG.finiteMoment X (ν n) (K n * q) = 0) →
    (∀ n, 0 < C n) →
    (∀ n x, x ∈ X →
      ν (n + 2) x * ((K (n + 1)).eval x) ^ 2 = C n * (ν n x * ((K n).eval x) ^ 2)) →
    (∀ᶠ n in atTop, a n ∈ Set.Ioo l r ∧ (K n).IsRoot (a n) ∧
      ∀ x, (K n).IsRoot x → if right then x ≤ a n else a n ≤ x) →
    (let endpoint := if right then r else l
     Tendsto (fun n ↦ (K (n + 1)).eval endpoint / (K n).eval endpoint) atTop (𝓝 1)) →
    ∃ L : ℝ, (if right then L < r else l < L) ∧ Tendsto a atTop (𝓝 L)

end RestartedCG
