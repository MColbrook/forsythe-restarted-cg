module

public import RestartedCG.DualRootIsolationStatement

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

/-- On the real line the nodal product of six ordered nodes can be
negative only in the three alternating open gaps. -/
def SixNodeNegativeNodalGaps : Prop :=
  ∀ (e : Fin 6 → ℝ) (t : ℝ), StrictMono e →
    let J := Finset.univ.image e
    let D := Lagrange.nodal J id
    D.eval t < 0 →
    t ∈ Set.Ioo (e 0) (e 1) ∨ t ∈ Set.Ioo (e 2) (e 3) ∨ t ∈ Set.Ioo (e 4) (e 5)

/-- The core recovery identity gives the four signs of the limiting
dual quadratic, when the limiting cubic has a root in each
of the three alternating open gaps. -/
def SixNodeQuadraticSigns : Prop :=
  ∀ (e : Fin 6 → ℝ) (P R : ℝ[X]) (u : ℝ → ℝ) (h x y z : ℝ), StrictMono e →
    let J := Finset.univ.image e
    let D := Lagrange.nodal J id
    x ∈ Set.Ioo (e 0) (e 1) → y ∈ Set.Ioo (e 2) (e 3) → z ∈ Set.Ioo (e 4) (e 5) →
    P = (X - C x) * (X - C y) * (X - C z) →
    0 < h → (∀ t ∈ J, 0 ≤ u t) →
    (∀ t ∈ J, u t * P.eval t = h * R.eval t / D.derivative.eval t) →
    0 ≤ R.eval (e 1) ∧ R.eval (e 2) ≤ 0 ∧ R.eval (e 3) ≤ 0 ∧ 0 ≤ R.eval (e 4)

end RestartedCG
