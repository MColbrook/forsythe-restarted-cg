module

public import RestartedCG.FiniteOrthogonalSimpleRealRootsStatement

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

/-- For nonzero values at the ordered nodes, the roots of a monic
orthogonal polynomial occupy strictly ordered gaps. -/
def FiniteOrthogonalGapRoots : Prop :=
  ∀ (m d : ℕ) (e : Fin (m + 1) → ℝ) (w : ℝ → ℝ) (P : ℝ[X]),
    let S := Finset.univ.image e
    StrictMono e → IsMonicOfDegree P d → d < m + 1 → (∀ x ∈ S, 0 < w x) →
    (∀ x ∈ S, P.eval x ≠ 0) →
    (∀ q : ℝ[X], q.natDegree < d → (∑ x ∈ S, w x * (P * q).eval x) = 0) →
    ∃ (r : Fin d → ℝ) (j : Fin d → Fin m),
      StrictMono r ∧ StrictMono j ∧
      (∀ i, P.IsRoot (r i)) ∧
      (∀ i, r i ∈ Set.Ioo (e (j i).castSucc) (e (j i).succ)) ∧
      P = ∏ i, (X - C (r i))

end RestartedCG
