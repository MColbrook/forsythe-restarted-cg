module

public import RestartedCG.SixNodeWindowRootOrbitStatement

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

/-- Finitely many exterior nodes outside two closed gaps admit
pairwise disjoint open windows separated from the two gaps. -/
def FiniteExteriorWindows : Prop :=
  ∀ (A : Finset ℝ) (a b c d : ℝ),
    a < b → b < c → c < d →
    (∀ g ∈ A, g ∉ Set.Icc a b ∧ g ∉ Set.Icc c d) →
    ∃ (l r : ℝ → ℝ),
      let I := Fin 2 ⊕ ↥A
      let L : I → ℝ := Sum.elim (fun i ↦ if i = 0 then a else c) (fun g ↦ l g)
      let U : I → ℝ := Sum.elim (fun i ↦ if i = 0 then b else d) (fun g ↦ r g)
      (∀ g ∈ A, l g < g ∧ g < r g) ∧
      (∀ g ∈ A, ∀ q ∈ A, q ≠ g → q < l g ∨ r g < q) ∧
      (∀ g ∈ A, (r g < a ∨ b < l g) ∧ (r g < c ∨ d < l g)) ∧
      Pairwise (fun i j ↦ Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j)))

end RestartedCG
