module

public import RestartedCG.CanonicalZeroExtensionStatement
public import RestartedCG.FiniteAffineWeightChartStatement

@[expose] public section


open Polynomial ProofProject

namespace RestartedCG

/-- A core whose nodal product has the common positive-phase value
gives a cube-zero affine return defect after adding zero-weight nodes
with squared multiplier one. -/
def CanonicalFaceReturnCubeZero.{u} : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (S : Finset ι) (s : ℕ)
    (lam : ι → ℝ) (p : ↥S) (x : {i : ↥S // i ≠ p} → ℝ),
    let mu := fun i : ↥S ↦ lam i
    let ws := reconstructUnitWeights p x
    let w := extendWeightsByZero S ws
    let T := generalMonicSquaredWeightMap s lam
    let H := canonicalMonicEnergy s lam
    let P := canonicalMonicPolynomial s lam
    let u := weightCoordinatesWithout (p : ι) w
    let G := weightCoordinatesWithout (p : ι) ∘ T ∘ T ∘ reconstructUnitWeights (p : ι)
    (finiteMomentGram s lam w).det ≠ 0 →
    (finiteMomentGram s lam (T w)).det ≠ 0 →
    H w ≠ 0 → H (T w) = H w →
    (∀ i ∈ S, (P w).eval (lam i) * (P (T w)).eval (lam i) = H (T w)) →
    (∀ i ∉ S, ((P w).eval (lam i) * (P (T w)).eval (lam i)) ^ 2 = H w * H (T w)) →
    G u = u ∧ (fderiv ℝ G u - 1) ^ 3 = 0

end RestartedCG
