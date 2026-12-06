module
public import Krylov.ClassificationTarget
public import Mathlib.Topology.Instances.AddCircle.Real

/-! Matrix minimisation with a nullspace, rectangular least squares, and rotations. -/
@[expose] public section
noncomputable section
open Filter Polynomial Finset
open scoped BigOperators InnerProductSpace Topology
namespace ForsytheKrylov.RangeContract
open ClassificationTarget

def ShortHermitian (s : ℕ) : Prop := ∀ n (A : CMat n) b x, A.IsHermitian → mrRun s A b x →
  (∃ k, ∀ z, length (residual A b (x k)) ≤ length (residual A b z)) ∨
  ∀ j : Fin 2, ∃ v, Tendsto (fun k => direction (residual A b (x (2*k+j.val)))) atTop (𝓝 v)

section Rectangular
variable {𝕜 : Type} [RCLike 𝕜] {E F : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

def candidates (C : E →ₗ[𝕜] F) (s : ℕ) (r : F) : Set E :=
  {u | ∃ α : Fin s → 𝕜, u = ∑ j, α j • (((C.adjoint.comp C)^j.val) (C.adjoint r))}

def lsCycle (C : E →ₗ[𝕜] F) (s : ℕ) (b : Bool) (r r' : F) :=
  let f := fun v : F => if b then ‖C.adjoint v‖^2 else ‖v‖^2
  ∃ u ∈ candidates C s r, r'=r-C u ∧ ∀ v ∈ candidates C s r, f r' ≤ f (r-C v)

def LeastSquaresLimit : Prop := ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (C : E →ₗ[ℂ] F) (s : ℕ) (_ : 1 ≤ s) (b : Bool) (r : ℕ → F),
  (∀ k, lsCycle C s b (r k) (r (k+1))) →
  Tendsto (fun k => C.adjoint (r k)) atTop (𝓝 0) ∧
  Tendsto r atTop (𝓝 (r 0-C.range.starProjection (r 0)))
end Rectangular

def MinAres : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (A : E →ₗ[ℝ] E) (_ : A.adjoint=A) (s : ℕ) (p : ℝ[X]) (r b x : E),
  let u := aeval A p r
  ((∀ q : ℝ[X], q.degree ≤ s → q.eval 0=1 → ‖A u‖ ≤ ‖A (aeval A q r)‖) ↔
   (∀ q : ℝ[X], q.degree ≤ s → q.eval 0=1 → ‖aeval A p (A r)‖ ≤ ‖aeval A q (A r)‖)) ∧
  A u = aeval A p (A r) ∧ (∃! z : E, z ∈ A.range ∧ A z = A r) ∧
  b-A x-A.range.starProjection (b-A x) = b-A.range.starProjection b

def CirclePhase : Prop := ∀ (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 0 < q) (_ : q ≤ 1/2)
  (x : AddCircle (2*Real.pi)),
  let a := fun k : ℕ => ((N+k : ℕ):ℝ)^(-q)
  let nominal := fun k => x+((∑ j ∈ range k, a j : ℝ) : AddCircle (2*Real.pi))
  let actual := fun k => x+((∑ j ∈ range k, (a j+(a j)^2) : ℝ) : AddCircle (2*Real.pi))
  (∀ k, actual (k+1) = actual k+((a k+(a k)^2:ℝ):AddCircle (2*Real.pi))) ∧
  (∀ k (t : ℝ), (t+(a k+(a k)^2))-(t+a k)=(a k)^2 ∧
    HasDerivAt (fun u : ℝ => (u+(a k+(a k)^2))-(u+a k)) 0 t) ∧
  ∀ φ : ℝ, ∃ i : ℕ → ℕ, StrictMono i ∧
    Tendsto (fun k => actual (i k)-nominal (i k)) atTop (𝓝 (φ:AddCircle (2*Real.pi)))

end ForsytheKrylov.RangeContract
