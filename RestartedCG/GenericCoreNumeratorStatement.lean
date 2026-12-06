module

public import RestartedCG.GenericCoreDivisionStatement

@[expose] public section


namespace RestartedCG

open Polynomial

/-- The common numerator of the barycentric sum with residues `w D`. -/
noncomputable def genericCoreNumerator (s : ℕ) (ξ w : Fin (s + 2) → ℝ) (D : ℝ[X]) : ℝ[X] :=
  let Δ := Lagrange.nodal Finset.univ ξ
  Lagrange.interpolate Finset.univ ξ (fun i ↦ w i * D.eval (ξ i) * Δ.derivative.eval (ξ i))

/-- Orthogonality at the `s + 2` nodes gives the linear numerator and
its leading coefficient, the squared norm of the monic polynomial. -/
def genericCoreNumeratorStatement : Prop :=
  ∀ (s : ℕ) (ξ w : Fin (s + 2) → ℝ) (D : ℝ[X]),
    let Δ := Lagrange.nodal Finset.univ ξ
    let ν := ∑ i, w i * (D.eval (ξ i)) ^ 2
    let N := genericCoreNumerator s ξ w D
    let a := -N.coeff 0 / ν
    0 < s → Function.Injective ξ → IsMonicOfDegree D s → 0 < ν →
    (∀ p : ℝ[X], p.natDegree < s → ∑ i, w i * D.eval (ξ i) * p.eval (ξ i) = 0) →
    N = C ν * (X - C a) ∧
    (∀ i, w i * D.eval (ξ i) = ν * (ξ i - a) / Δ.derivative.eval (ξ i))

end RestartedCG
