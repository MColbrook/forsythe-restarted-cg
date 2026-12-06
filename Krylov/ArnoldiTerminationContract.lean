module
public import Krylov.ArnoldiCGContract

@[expose] public section
noncomputable section
namespace ForsytheKrylov.ArnoldiTerminationContract
open HermitianContract Polynomial
open scoped BigOperators

/-- Spectral Arnoldi with the zero vector marking the first terminating cycle. -/
def run {n : ℕ} (s : ℕ) (x : Fin n → ℝ) (v : ℕ → Vec n) (P : ℕ → ℝ[X]) : Prop :=
  (∑ i, v 0 i ^ 2) = 1 ∧ ∀ k, v k ≠ 0 →
    let w := fun i => (v k i)^2
    (P k).Monic ∧ (P k).natDegree=s ∧
    (∀ Q : ℝ[X], Q.Monic → Q.natDegree=s → energy x w (P k) ≤ energy x w Q) ∧
    ∀ i, v (k+1) i = (P k).eval (x i)*v k i/Real.sqrt (energy x w (P k))

/-- A Hermitian spectral Arnoldi run terminates at its first cycle or has
positive monic minimum at every restart. In the second case the signed
normalized recurrence holds at every index. -/
def Dichotomy : Prop := ∀ (n s : ℕ) (x : Fin n → ℝ) (v : ℕ → Vec n) (P : ℕ → ℝ[X]),
  1 ≤ s → run s x v P → v 1=0 ∨ ArnoldiCGContract.orbit s x v P
end ForsytheKrylov.ArnoldiTerminationContract
