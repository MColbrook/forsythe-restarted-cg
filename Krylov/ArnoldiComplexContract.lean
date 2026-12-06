module
public import Krylov.ClassificationTarget

@[expose] public section
noncomputable section
open Polynomial Filter
open scoped Topology
namespace ForsytheKrylov.ArnoldiComplexContract
open ClassificationTarget

/-- Exact restarted Arnoldi with the monic choice of phase. A zero next
vector denotes termination of that cycle. -/
def run {n : ℕ} (s : ℕ) (cross : Bool) (A : CMat n) (v : ℕ → CVec n) (p : ℕ → ℂ[X]) : Prop :=
  length (v 0)=1 ∧ ∀ k, v k ≠ 0 →
    let B := if cross=true ∧ Odd k then A.conjTranspose else A
    let image := fun q : ℂ[X] ↦ (aeval B q).mulVec (v k)
    (p k).Monic ∧ (p k).natDegree=s ∧
      (∀ q : ℂ[X], q.Monic → q.natDegree=s → length (image (p k)) ≤ length (image q)) ∧
      v (k+1)=direction (image (p k))

def Good {n : ℕ} (v : ℕ → CVec n) : Prop :=
  (∃ k,v k=0) ∨ ∀ j : Fin 2, ∃ y, Tendsto (fun k ↦ v (2*k+j.val)) atTop (𝓝 y)

def Bad {n : ℕ} (v : ℕ → CVec n) : Prop :=
  (∀ k,v k≠0) ∧ ¬∃ y,Tendsto (fun k ↦ v (2*k)) atTop (𝓝 y)

def Classification : Prop := ∀ (n s : ℕ) (cross : Bool), 1 ≤ s →
  (∀ (A : CMat n) (v : ℕ → CVec n) (p : ℕ → ℂ[X]), A.IsHermitian → run s cross A v p →
    (s ≤ 3 ∨ gradeLE A (v 0) (s+3)) → Good v) ∧
  ((∃ (A : CMat n) (v : ℕ → CVec n) (p : ℕ → ℂ[X]), A.IsHermitian ∧ run s cross A v p ∧ Bad v) ↔
    4 ≤ s ∧ s+4 ≤ n)

end ForsytheKrylov.ArnoldiComplexContract
