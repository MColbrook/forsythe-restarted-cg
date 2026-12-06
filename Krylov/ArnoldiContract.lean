module
public import Mathlib
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped Topology
namespace ForsytheKrylov.ArnoldiContract
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def monicMinimum (s : ℕ) (D : E →ₗ[ℂ] E) (v : E) (p : ℂ[X]) : Prop :=
  p.Monic ∧ p.natDegree = s ∧ ∀ q : ℂ[X], q.Monic → q.natDegree = s →
    ‖aeval D p v‖ ≤ ‖aeval D q v‖

def normalize (v : E) := ((‖v‖⁻¹ : ℝ) : ℂ) • v

def orbit (s : ℕ) (D : ℕ → E →ₗ[ℂ] E) (v : ℕ → E) (p : ℕ → ℂ[X]) : Prop :=
  ∀ k, monicMinimum s (D k) (v k) (p k) ∧ v (k+1) = normalize (aeval (D k) (p k) (v k))

def shifted (a b : ℂ) (D : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := a • LinearMap.id + b • D

def phase (b : ℂ) (s k : ℕ) : ℂ := if Even k then 1 else (b/(‖b‖ : ℝ))^s

/-- The affine-line cross iteration on a self-adjoint operator, with
the complex phases of the actual normalised vectors. -/
def AffineCross : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (D : E →L[ℂ] E),
    IsSelfAdjoint D → ∀ (a b : ℂ), b ≠ 0 → ∀ (s : ℕ) (v : ℕ → E) (p : ℕ → ℂ[X]),
    let A := a • (1 : E →L[ℂ] E) + b • D
    orbit s (fun _ ↦ D.toLinearMap) v p →
    ∃ q : ℕ → ℂ[X], orbit s (fun k ↦ if Even k then A.toLinearMap else (star A).toLinearMap)
      (fun k ↦ phase b s k • v k) q ∧
      ∀ k (t : ℂ), let a' := if Even k then a else star a
                     let b' := if Even k then b else star b
                     (q k).eval (a'+b'*t) = b'^s*(p k).eval t

end ForsytheKrylov.ArnoldiContract
