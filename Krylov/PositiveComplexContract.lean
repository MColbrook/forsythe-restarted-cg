module
public import Krylov.ClassificationTarget
public import Mathlib
@[expose] public section
noncomputable section
namespace ForsytheKrylov.PositiveComplexContract
open ClassificationTarget Filter WithLp
open scoped Topology InnerProductSpace BigOperators ComplexOrder

def energyError {n : ℕ} (A : CMat n) (b z : CVec n) : ℝ :=
  let e := A⁻¹.mulVec b-z
  Real.sqrt (inner ℂ (toLp 2 e : EuclideanSpace ℂ (Fin n)) (toLp 2 (A.mulVec e))).re

def cgRun {n : ℕ} (s : ℕ) (A : CMat n) (b : CVec n) (x : ℕ → CVec n) : Prop :=
  ∀ k,residual A b (x k)≠0 →
    let U : Set (CVec n) := {z | ∃ c : Fin s → ℂ,z=x k+∑ j : Fin s,c j • (A^j.val).mulVec (residual A b (x k))}
    x (k+1)∈U ∧ ∀ z∈U,energyError A b (x (k+1))≤energyError A b z

def methodRun {n} (euclidean : Bool) (s : ℕ) (A : CMat n) (b : CVec n) (x : ℕ → CVec n) : Prop :=
  if euclidean then mrRun s A b x else cgRun s A b x

def CGGrade : Prop := ∀ n s (A : CMat n) (b : CVec n) (x : ℕ → CVec n),
  2 ≤ s → A.PosDef → gradeLE A (residual A b (x 0)) (s+3) → cgRun s A b x →
  good (fun k => residual A b (x k))

def DiagonalWitness (s n : ℕ) (euclidean : Bool) : Prop :=
  ∃ (nodes : Fin n → ℝ) (b : CVec n) (x : ℕ → CVec n),
    let A : CMat n := Matrix.diagonal (fun i => (nodes i : ℂ))
    (∀ i,0<nodes i) ∧ (∀ i,(b i).im=0) ∧ (∀ k i,(x k i).im=0) ∧
    methodRun euclidean s A b x ∧ badEven (fun k => residual A b (x k))

def PositiveClassification : Prop := ∀ n s : ℕ, 1 ≤ s → ∀ euclidean : Bool,
  ((∃ (A : CMat n) (b : CVec n) (x : ℕ → CVec n), A.PosDef ∧ methodRun euclidean s A b x ∧
     badEven (fun k => residual A b (x k))) ↔ 4 ≤ s ∧ s+4 ≤ n) ∧
  (¬(4 ≤ s ∧ s+4 ≤ n) → ∀ (A : CMat n) (b : CVec n) (x : ℕ → CVec n),
    A.PosDef → methodRun euclidean s A b x → good (fun k => residual A b (x k))) ∧
  ((4 ≤ s ∧ s+4 ≤ n) → DiagonalWitness s n euclidean)

def LeastDimensionClassification : Prop :=
  (GradeBound ∧ CGGrade) ∧ PositiveClassification ∧ HermitianClassification
end ForsytheKrylov.PositiveComplexContract
