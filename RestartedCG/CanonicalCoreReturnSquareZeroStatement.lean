module

public import RestartedCG.FiniteAffineWeightChartStatement
public import ProofProject.GeneralSquaredWeightFirstJet

@[expose] public section


open Polynomial ProofProject

namespace RestartedCG

/-- The canonical return on the affine unit-mass chart has square-zero
derivative defect at the positive spectral phase. All retained nodes of
this phase have product value equal to the common energy. -/
def CanonicalCoreReturnSquareZero.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (s : ℕ) (lam : ι → ℝ) (p : ι)
    (u : {i : ι // i ≠ p} → ℝ),
    let W := reconstructUnitWeights p
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let P := canonicalMonicPolynomial s lam
    let w := W u
    let G := weightCoordinatesWithout p ∘ T ∘ T ∘ W
    (finiteMomentGram s lam w).det ≠ 0 →
    (finiteMomentGram s lam (T w)).det ≠ 0 →
    H w ≠ 0 → H (T w) = H w →
    (∀ i, (P w).eval (lam i) * (P (T w)).eval (lam i) = H (T w)) →
    G u = u ∧ (fderiv ℝ G u - 1) ^ 2 = 0

end RestartedCG
