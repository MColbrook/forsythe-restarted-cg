module

public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section


open Polynomial ProofProject

namespace RestartedCG

/-- At a phase with zero nodal product defect, the two-step difference
of the canonical coefficient vectors has zero first derivative. -/
def CanonicalReturnCoefficientFlatness.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (s : ℕ) (lam w : ι → ℝ),
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let P := canonicalMonicPolynomial s lam
    let C := generalMonicCoefficients s lam
    (finiteMomentGram s lam w).det ≠ 0 →
    (finiteMomentGram s lam (T w)).det ≠ 0 →
    (finiteMomentGram s lam (T (T w))).det ≠ 0 →
    H w ≠ 0 → H (T w) ≠ 0 →
    (∀ i, (P w).eval (lam i) * (P (T w)).eval (lam i) = H (T w)) →
    ∀ j : Fin s, HasFDerivAt (fun v ↦ C (T (T v)) j - C v j) (0 : (ι → ℝ) →L[ℝ] ℝ) w

end RestartedCG
