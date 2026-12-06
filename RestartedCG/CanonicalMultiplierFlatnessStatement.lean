module

public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section


open Polynomial ProofProject

namespace RestartedCG

/-- At a canonical two-cycle on which the nodal product equals the
common energy, the squared multiplier based on the next energy has
the same value and derivative before and after the return. -/
def CanonicalMultiplierFlatness.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (s : ℕ) (lam w : ι → ℝ),
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let P := canonicalMonicPolynomial s lam
    let B := fun v i ↦ ((P v).eval (lam i) * (P (T v)).eval (lam i) / H (T v)) ^ 2
    (finiteMomentGram s lam w).det ≠ 0 →
    (finiteMomentGram s lam (T w)).det ≠ 0 →
    H w ≠ 0 → H (T w) = H w →
    (∀ i, (P w).eval (lam i) * (P (T w)).eval (lam i) = H (T w)) →
    T (T w) = w ∧
    ∀ i, B w i = 1 ∧
      HasFDerivAt (fun v ↦ B (T (T v)) i - B v i) (0 : (ι → ℝ) →L[ℝ] ℝ) w

end RestartedCG
