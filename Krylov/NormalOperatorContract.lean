module

public import Mathlib

/-! General finite-dimensional normal operator statement, using the canonical spectral
    projections from the continuous functional calculus. -/
@[expose] public section
noncomputable section
open Filter Topology Polynomial ComplexConjugate
open scoped BigOperators

namespace ForsytheKrylov.NormalOperatorContract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E]

noncomputable local instance specFin (A : E →L[ℂ] E) : Fintype (spectrum ℂ A) := by
  apply Set.Finite.fintype
  rw [ContinuousLinearMap.spectrum_eq]
  exact Module.End.finite_spectrum _

def P (A : E →L[ℂ] E) (hA : IsStarNormal A) (z : spectrum ℂ A) : E →L[ℂ] E :=
  cfcHom hA (⟨fun w => if w = z then 1 else 0, continuous_of_discreteTopology⟩ : C(spectrum ℂ A,ℂ))

abbrev Active (A : E →L[ℂ] E) (hA : IsStarNormal A) (v : E) :=
  {z : spectrum ℂ A // P A hA z v ≠ 0}

noncomputable local instance activeFin (A : E →L[ℂ] E) (hA : IsStarNormal A) (v : E) :
    Fintype (Active A hA v) := by classical exact Subtype.fintype _

def OperatorPhases : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    (A : V →L[ℂ] V) (hA : IsStarNormal A) (_ : IsUnit A)
    (s : ℕ) (_ : 1 ≤ s) (r : ℕ → V) (p : ℕ → ℂ[X]),
    (∀ k, (p k).degree ≤ s ∧ (p k).eval 0 = 1 ∧
      (∀ q : ℂ[X], q.degree ≤ s → q.eval 0 = 1 →
        ‖aeval A.toLinearMap (p k) (r k)‖^2 ≤ ‖aeval A.toLinearMap q (r k)‖^2) ∧
      r (k+1) = aeval A.toLinearMap (p k) (r k)) →
    Fintype.card (Active A hA (r 0)) = s+1 →
    let L := fun i => (Lagrange.basis Finset.univ
      (fun j : Active A hA (r 0) => (j.val.val : ℂ)) i).eval 0
    let w := fun k (i : Active A hA (r 0)) => ‖P A hA i.val (r k)‖^2/‖r k‖^2
    let y := fun k => (↑(‖r k‖⁻¹) : ℂ) • r k
    (∀ k i, w (k+2) i = w k i ∧ P A hA i.val (y (k+2)) =
      (conj (L i)/L i) • P A hA i.val (y k)) ∧
    (∀ k, ‖r (k+1)‖/‖r k‖ = (Real.sqrt (∑ i, Complex.normSq (L i) / w 0 i))⁻¹) ∧
    ∀ j : ℕ, (∃ l, Tendsto (fun k => y (2*k+j)) atTop (𝓝 l)) ↔ ∀ i, (L i).im = 0

end ForsytheKrylov.NormalOperatorContract
