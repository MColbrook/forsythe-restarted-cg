module
public import Krylov.HermitianContract

/-! Matrix statements for the classification by restart length and dimension. -/

@[expose] public section
namespace ForsytheKrylov.ClassificationTarget
open Filter Set
open scoped Topology BigOperators
noncomputable section

abbrev CVec (n : ℕ) := Fin n → ℂ
abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def length {n : ℕ} (v : CVec n) : ℝ := Real.sqrt (∑ i, Complex.normSq (v i))
def residual {n : ℕ} (A : CMat n) (b x : CVec n) : CVec n := b - A.mulVec x
def direction {n : ℕ} (v : CVec n) : CVec n := ((length v)⁻¹ : ℝ) • v

/-- Activity means the residual has a nonzero inner product with a vector
in the eigenspace; repeated eigenvalues enter the grade just once. -/
def active {n : ℕ} (A : CMat n) (r : CVec n) (t : ℂ) : Prop :=
  ∃ v : CVec n, A.mulVec v = t • v ∧ (∑ i, star (v i) * r i) ≠ 0

def gradeLE {n : ℕ} (A : CMat n) (r : CVec n) (m : ℕ) : Prop :=
  ∃ S : Finset ℂ, S.card ≤ m ∧ ∀ t, active A r t → t ∈ S

/-- On nonsingular Hermitian systems GMRES and MINRES solve the same exact
Euclidean minimisation problem. The update is only required before termination. -/
def mrRun {n : ℕ} (s : ℕ) (A : CMat n) (b : CVec n) (x : ℕ → CVec n) : Prop :=
  ∀ k, residual A b (x k) ≠ 0 →
    let S : Set (CVec n) := {z | ∃ c : Fin s → ℂ,
      z = x k + ∑ j : Fin s, c j • (A^(j : ℕ)).mulVec (residual A b (x k))}
    x (k+1) ∈ S ∧ ∀ z ∈ S, length (residual A b (x (k+1))) ≤ length (residual A b z)

def good {n : ℕ} (r : ℕ → CVec n) :=
  (∃ k, r k = 0) ∨ ∀ j : Fin 2, ∃ y, Tendsto (fun k : ℕ ↦ direction (r (2*k+j.val))) atTop (𝓝 y)

def badEven {n : ℕ} (r : ℕ → CVec n) :=
  (∀ k, r k ≠ 0) ∧ ¬ ∃ y, Tendsto (fun k : ℕ ↦ direction (r (2*k))) atTop (𝓝 y)

def GradeBound : Prop := ∀ (n s : ℕ) (A : CMat n) (b : CVec n) (x : ℕ → CVec n),
  2 ≤ s → A.IsHermitian → IsUnit A.det → gradeLE A (residual A b (x 0)) (s+3) →
  mrRun s A b x → good (fun k ↦ residual A b (x k))

open HermitianContract in
def PositiveClassification : Prop :=
  ∀ s n : ℕ, 1 ≤ s → ∀ euclidean : Bool,
    let trajectory := fun (A : Mat n) (b x₀ : Vec n) (x : ℕ → Vec n) ↦
      run s A b x₀ x (if euclidean then (fun z ↦ HermitianContract.length (res A b z)) else errorLength A b)
    ((∃ (A : Mat n) (b x₀ : Vec n) (x : ℕ → Vec n), A.PosDef ∧ trajectory A b x₀ x ∧
      (∀ k, res A b (x k) ≠ 0) ∧ ¬ ∃ y, convergence (fun k ↦ directions A b x (2*k)) y) ↔
        4 ≤ s ∧ s+4 ≤ n) ∧
    (¬(4 ≤ s ∧ s+4 ≤ n) → ∀ (A : Mat n) (b x₀ : Vec n) (x : ℕ → Vec n),
      A.PosDef → trajectory A b x₀ x → (∃ k, res A b (x k) = 0) ∨
        ∀ j : Fin 2, ∃ y, convergence (fun k ↦ directions A b x (2*k+j.val)) y)

def MixedWitness (s n : ℕ) : Prop :=
  ∃ (nodes : Fin n → ℝ) (b : CVec n) (x : ℕ → CVec n),
    let A : CMat n := Matrix.diagonal (fun i ↦ (nodes i : ℂ))
    (∀ i, nodes i ≠ 0) ∧ (∀ i, (b i).im = 0) ∧ (∀ k i, ((x k) i).im = 0) ∧
    mrRun s A b x ∧ badEven (fun k ↦ residual A b (x k)) ∧
    (∀ k, (∃ t : ℝ, t < 0 ∧ active A (residual A b (x k)) t) ∧
      ∃ t : ℝ, 0 < t ∧ active A (residual A b (x k)) t) ∧
    (n = s+4 → Function.Injective nodes ∧ ∀ k i, active A (residual A b (x k)) (nodes i))

def HermitianClassification : Prop :=
  ∀ n s : ℕ, 1 ≤ s →
    ((∃ (A : CMat n) (b : CVec n) (x : ℕ → CVec n), A.IsHermitian ∧ IsUnit A.det ∧
      mrRun s A b x ∧ badEven (fun k ↦ residual A b (x k))) ↔ (4 ≤ s ∧ s+4 ≤ n)) ∧
    (¬(4 ≤ s ∧ s+4 ≤ n) → ∀ (A : CMat n) (b : CVec n) (x : ℕ → CVec n),
      A.IsHermitian → IsUnit A.det → mrRun s A b x → good (fun k ↦ residual A b (x k))) ∧
    ((4 ≤ s ∧ s+4 ≤ n) → MixedWitness s n)

def LeastDimensionClassification : Prop := GradeBound ∧ PositiveClassification ∧ HermitianClassification

end
end ForsytheKrylov.ClassificationTarget
