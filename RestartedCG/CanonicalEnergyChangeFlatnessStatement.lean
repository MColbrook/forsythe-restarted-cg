module

public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section


open Polynomial ProofProject
open scoped BigOperators

namespace RestartedCG

/-- The exact canonical variance identity for signed weights.
The factor of total mass permits differentiation in the ambient space. -/
def CanonicalSignedVariance.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (s : ℕ) (lam w : ι → ℝ),
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let P := canonicalMonicPolynomial s lam
    (finiteMomentGram s lam w).det ≠ 0 → H w ≠ 0 →
    (∑ i, w i * ((P w).eval (lam i) * (P (T w)).eval (lam i) - H (T w)) ^ 2) =
      H (T w) * (H (T w) * (∑ i, w i) - H w)

/-- On the unit-mass hyperplane the displayed function is the change
in monic energy. Its derivative vanishes at zero nodal product defect. -/
def CanonicalEnergyChangeFlatness.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (s : ℕ) (lam w : ι → ℝ),
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let P := canonicalMonicPolynomial s lam
    (finiteMomentGram s lam w).det ≠ 0 →
    (finiteMomentGram s lam (T w)).det ≠ 0 →
    H w ≠ 0 → H (T w) ≠ 0 →
    (∀ i, (P w).eval (lam i) * (P (T w)).eval (lam i) = H (T w)) →
    HasFDerivAt (fun v ↦ H (T v) * (∑ i, v i) - H v) (0 : (ι → ℝ) →L[ℝ] ℝ) w

end RestartedCG
