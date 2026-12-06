module
public import Krylov.PositiveComplexContract

/-! The square-root correspondence for independent exact runs and their directions. -/
@[expose] public section
noncomputable section
namespace ForsytheKrylov.PositiveComplexRunsContract
open ClassificationTarget PositiveComplexContract Filter
open scoped Topology ComplexOrder MatrixOrder

def IndependentRuns : Prop := ∀ (n s : ℕ) (A : CMat n), A.PosDef →
  ∀ (b d : CVec n) (x z : ℕ → CVec n), cgRun s A b x → mrRun s A d z →
  let u := fun k => residual A b (x k)
  let r := fun k => residual A d (z k)
  u 0 = (CFC.sqrt A).mulVec (r 0) →
  ∀ k, (∀ j < k,r j ≠ 0) → u k = (CFC.sqrt A).mulVec (r k) ∧ (u k=0 ↔ r k=0)

abbrev Sphere (n : ℕ) := {v : CVec n // length v=1}

def Cluster {n : ℕ} (v : ℕ → CVec n) : Set (CVec n) :=
  {z | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => v (φ k)) atTop (𝓝 z)}

def DirectionCorrespondence : Prop := ∀ (n : ℕ) (A : CMat n), A.PosDef →
  let S := CFC.sqrt A
  (∃ f : Sphere n ≃ₜ Sphere n, (∀ v, (f v).val=direction (S.mulVec v.val)) ∧
      ∀ v, (f.symm v).val=direction (S⁻¹.mulVec v.val)) ∧
  ∀ r : ℕ → CVec n, (∀ k,r k ≠ 0) → ∀ j : ℕ,
    Cluster (fun k => direction (S.mulVec (r (2*k+j)))) =
      (fun v => direction (S.mulVec v)) '' Cluster (fun k => direction (r (2*k+j)))

end ForsytheKrylov.PositiveComplexRunsContract
