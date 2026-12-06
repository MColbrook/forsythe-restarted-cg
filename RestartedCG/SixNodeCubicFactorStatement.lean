module

public import RestartedCG.SixNodeGeometryStatement
public import RestartedCG.FiniteOrthogonalSimpleRealRootsStatement

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

/-- A limiting cubic on the six ordered core nodes has one root
in each alternating gap when its zeros have negative nodal product. -/
def SixNodeCubicFactor : Prop :=
  ∀ (e : Fin 6 → ℝ) (P : ℝ[X]) (S : Finset ℝ) (w : ℝ → ℝ), StrictMono e →
    let J := Finset.univ.image e
    let D := Lagrange.nodal J id
    S ⊆ J → 3 < S.card → IsMonicOfDegree P 3 →
    (∀ t ∈ S, 0 < w t) →
    (∀ q : ℝ[X], q.natDegree < 3 → (∑ t ∈ S, w t * (P * q).eval t) = 0) →
    (∀ t, P.IsRoot t → D.eval t < 0) →
    ∃ a ∈ Set.Ioo (e 0) (e 1), ∃ b ∈ Set.Ioo (e 2) (e 3),
      ∃ c ∈ Set.Ioo (e 4) (e 5), P = (X - C a) * (X - C b) * (X - C c)

end RestartedCG
