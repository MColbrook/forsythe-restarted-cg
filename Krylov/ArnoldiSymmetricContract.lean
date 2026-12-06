module
public import Mathlib
@[expose] public section
noncomputable section
open Filter Polynomial Matrix
open scoped BigOperators Topology
namespace ForsytheKrylov.ArnoldiSymmetricContract
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ
def length {n : ℕ} (v : Vec n) := Real.sqrt (∑ i, v i^2)
def act {n : ℕ} (A : Mat n) (P : ℝ[X]) (v : Vec n) : Vec n :=
  ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j • (A^j).mulVec v

/-- The initial grade is the least degree of a monic polynomial
annihilating the starting vector. -/
def gradeLE {n : ℕ} (A : Mat n) (v : Vec n) (m : ℕ) : Prop :=
  ∃ q : ℝ[X], q.Monic ∧ q.natDegree ≤ m ∧ act A q v = 0

def run {n : ℕ} (s : ℕ) (cross : Bool) (A : Mat n) (v : ℕ → Vec n) (P : ℕ → ℝ[X]) : Prop :=
  length (v 0) = 1 ∧ ∀ k, v k ≠ 0 →
    let B := if cross=true ∧ Odd k then A.transpose else A
    (P k).Monic ∧ (P k).natDegree=s ∧
      (∀ q : ℝ[X], q.Monic → q.natDegree=s → length (act B (P k) (v k)) ≤ length (act B q (v k))) ∧
      v (k+1) = (length (act B (P k) (v k)))⁻¹ • act B (P k) (v k)

def bad {n : ℕ} (v : ℕ → Vec n) : Prop :=
  (∀ k, v k ≠ 0) ∧ ¬∃ y, Tendsto (fun k ↦ v (2*k)) atTop (𝓝 y)

def Classification : Prop :=
  ∀ (n s : ℕ) (cross : Bool), 1 ≤ s →
    ((∀ (A : Mat n) (v : ℕ → Vec n) (P : ℕ → ℝ[X]), A.IsSymm → run s cross A v P →
      (s ≤ 3 ∨ gradeLE A (v 0) (s+3)) →
      (∃ k, v k = 0) ∨ ∀ j : Fin 2, ∃ y, Tendsto (fun k ↦ v (2*k+j.val)) atTop (𝓝 y)) ∧
    ((∃ (A : Mat n) (v : ℕ → Vec n) (P : ℕ → ℝ[X]), A.IsSymm ∧ run s cross A v P ∧ bad v) ↔
      4 ≤ s ∧ s+4 ≤ n))

end ForsytheKrylov.ArnoldiSymmetricContract
