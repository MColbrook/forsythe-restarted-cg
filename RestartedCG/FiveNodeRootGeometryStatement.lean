module

public import Mathlib

@[expose] public section


open Set

namespace RestartedCG

/-- The signed product of the five nodal factors. -/
noncomputable def fiveNodeNodalValue (e : Fin 5 → ℝ) (z : ℝ) : ℝ := ∏ i, (z - e i)

/-- The two middle gaps are the only possibilities for the missing
cubic root. The two cases are exchanged by reflection. -/
def FiveNodeRootGeometry : Prop :=
  ∀ (e : Fin 5 → ℝ) (r : Fin 3 → ℝ) (j : Fin 3 → Fin 4) (α h : ℝ),
    StrictMono e → StrictMono j → 0 < h →
    (∀ i, r i ∈ Ioo (e (j i).castSucc) (e (j i).succ)) →
    (∀ i, fiveNodeNodalValue e (r i) * (r i - α) = -h) →
    (j 0 = 0 ∧ j 1 = 2 ∧ j 2 = 3 ∧ e 2 < α ∧ r 1 < α ∧ α < r 2 ∧
      (∏ i, (α - r i)) < 0 ∧ ∀ z ∈ Icc (e 1) (e 2), 0 ≤ fiveNodeNodalValue e z * (z - α)) ∨
    (j 0 = 0 ∧ j 1 = 1 ∧ j 2 = 3 ∧ α < e 2 ∧ r 0 < α ∧ α < r 1 ∧
      0 < (∏ i, (α - r i)) ∧ ∀ z ∈ Icc (e 2) (e 3), 0 ≤ fiveNodeNodalValue e z * (z - α))

end RestartedCG
