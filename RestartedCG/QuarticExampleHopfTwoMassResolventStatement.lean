module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- The exact determinant and coordinate resolvent bounds in (S.5.12).
The equilibrium identity gives both row sums of D V_c as two. -/
def PrescribedHopfTwoMassResolvent : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ),
    (∀ i, ∑ j, A i j = 2) → 1 < ω →
    let θ := -(ω : ℂ) ^ 2 - (ω : ℂ) * Complex.I
    let T := θ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.map Complex.ofRealHom
    ω ^ 2 ≤ ‖T.det‖ ∧ 1 < ‖T.det‖ ∧
    ∀ (x y : Fin 2 → ℂ) (D Y : ℝ), T.mulVec x = y → 0 ≤ D → 0 ≤ Y →
      (∀ i j, ‖T i j‖ ≤ D) → (∀ i, ‖y i‖ ≤ Y) →
      ∀ i, ‖x i‖ ≤ 2 * D * Y

end ForsytheCG
