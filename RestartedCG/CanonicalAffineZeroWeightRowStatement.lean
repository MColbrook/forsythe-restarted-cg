module

public import RestartedCG.FiniteAffineWeightChartStatement
public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section


open Polynomial ProofProject

namespace RestartedCG

/-- An absent coordinate with squared multiplier one has an identity row
in the derivative of the canonical two-restart map in affine coordinates. -/
def CanonicalAffineZeroWeightRow.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (s : ℕ) (lam : ι → ℝ)
    (p : ι) (u : {i : ι // i ≠ p} → ℝ) (i : {i : ι // i ≠ p}),
    let W := reconstructUnitWeights p
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let P := canonicalMonicPolynomial s lam
    let w := W u
    let G := weightCoordinatesWithout p ∘ T ∘ T ∘ W
    (finiteMomentGram s lam w).det ≠ 0 →
    (finiteMomentGram s lam (T w)).det ≠ 0 →
    H w ≠ 0 → H (T w) ≠ 0 →
    u i = 0 →
    ((P w).eval (lam i) * (P (T w)).eval (lam i)) ^ 2 = H w * H (T w) →
    ∀ z, (fderiv ℝ G u z) i = z i

end RestartedCG
