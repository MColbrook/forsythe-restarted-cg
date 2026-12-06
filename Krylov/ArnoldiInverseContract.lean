module
public import Krylov.ArnoldiContract
@[expose] public section
noncomputable section
open Polynomial
namespace ForsytheKrylov.ArnoldiContract

/-- Starting with any actual affine cross iteration, removing its phase
gives an Arnoldi iteration on the self-adjoint operator. -/
def AffineCrossInverse : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : E →L[ℂ] E), IsSelfAdjoint D → ∀ (a b : ℂ), b≠0 →
    ∀ (s : ℕ) (v : ℕ → E) (q : ℕ → ℂ[X]),
      let A := a • (1 : E →L[ℂ] E)+b • D
      orbit s (fun k ↦ if Even k then A.toLinearMap else (star A).toLinearMap) v q →
      ∃ p : ℕ → ℂ[X], orbit s (fun _ ↦ D.toLinearMap) (fun k ↦ (phase b s k)⁻¹ • v k) p ∧
        ∀ k (t : ℂ), let a' := if Even k then a else star a
                       let b' := if Even k then b else star b
                       (q k).eval (a'+b'*t)=b'^s*(p k).eval t

end ForsytheKrylov.ArnoldiContract
