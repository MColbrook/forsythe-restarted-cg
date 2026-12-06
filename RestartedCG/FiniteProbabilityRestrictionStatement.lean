module

public import Mathlib

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- Renormalising the retained weights changes the full probability vector by exactly twice the
omitted mass in ℓ¹. -/
def FiniteProbabilityRestriction.{u} : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι], ∀ (S : Finset ι) (w : ι → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    let m := ∑ i ∈ S, w i
    0 < m →
    let v := fun i ↦ if i ∈ S then w i / m else 0
    (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧
      (∀ i ∈ S, (0 < v i ↔ 0 < w i)) ∧
      (∑ i, |w i - v i|) = 2 * (1 - m)

end ForsytheCG
