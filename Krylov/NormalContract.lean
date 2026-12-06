module

public import Mathlib

/-! Spectral phases and norm ratios for GMRES on normal operators. -/
@[expose] public section
noncomputable section
open Filter Topology Polynomial ComplexConjugate
open scoped BigOperators

namespace ForsytheKrylov.NormalContract

/-- Ordinary GMRES on its active orthogonal spectral components. The mass of a family of
components is its squared Euclidean norm. Indexing by Fin (s+1) imposes the exact grade.
We quantify over the restart polynomials using the original minimization problem. -/
def GradeOneMore : Prop :=
  ∀ (s : ℕ) (_ : 1 ≤ s) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (nodes : Fin (s+1) → ℂ) (_ : Function.Injective nodes) (_ : ∀ i, nodes i ≠ 0)
    (r : ℕ → Fin (s+1) → E) (p : ℕ → ℂ[X]) (_ : ∀ i, r 0 i ≠ 0),
    let mass := fun u : Fin (s+1) → E => ∑ i, ‖u i‖^2
    let L := fun i => (Lagrange.basis Finset.univ nodes i).eval 0
    let w := fun k i => ‖r k i‖^2 / mass (r k)
    let y := fun k i => (↑(Real.sqrt (mass (r k)))⁻¹ : ℂ) • r k i
    (∀ k, (p k).degree < (s+1 : ℕ) ∧ (p k).eval 0 = 1 ∧
      (∀ q : ℂ[X], q.degree < (s+1 : ℕ) → q.eval 0 = 1 →
        mass (fun i => (p k).eval (nodes i) • r k i) ≤ mass (fun i => q.eval (nodes i) • r k i)) ∧
      ∀ i, r (k+1) i = (p k).eval (nodes i) • r k i) →
    (∀ k i, r k i ≠ 0 ∧ w (k+2) i = w k i ∧ y (k+2) i = (conj (L i) / L i) • y k i) ∧
    (∀ k, Real.sqrt (mass (r (k+1))) / Real.sqrt (mass (r k)) =
      (Real.sqrt (∑ i, Complex.normSq (L i) / w 0 i))⁻¹) ∧
    ∀ j : ℕ, (∃ z : Fin (s+1) → E,
      Tendsto (fun k : ℕ => y (2*k+j)) atTop (𝓝 z)) ↔ ∀ i, (L i).im = 0

/-- The coordinate z = x+iy identifies the real matrix ((3,-4),(4,3))/5 with
    multiplication by (3+4i)/5. The Krylov correction parameter is real. -/
def PlaneCircle : Prop :=
  ∀ (r : ℕ → ℂ) (t : ℕ → ℝ) (_ : r 0 ≠ 0),
    let zeta : ℂ := ⟨3/5, 4/5⟩
    (∀ k, r (k+1) = r k - (t k : ℂ) * (zeta * r k) ∧
      ∀ a : ℝ, ‖r k - (t k : ℂ) * (zeta * r k)‖^2 ≤ ‖r k - (a : ℂ) * (zeta * r k)‖^2) →
    (∀ k, r k ≠ 0 ∧ ‖r (k+1)‖ / ‖r k‖ = 4/5) ∧
    ∀ (j : ℕ) (v : Circle), ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (fun k => r (2*f k+j) / (↑‖r (2*f k+j)‖ : ℂ)) atTop (𝓝 (v : ℂ))

end ForsytheKrylov.NormalContract
