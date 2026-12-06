module
public import Krylov.RangeContract
public import Krylov.ApplicationsContract
public import Krylov.NormalOperatorContract
/-! Consequences for residuals and affine Krylov spaces. -/
@[expose] public section
noncomputable section
open Polynomial Filter Set Matrix WithLp
open scoped Topology BigOperators ComplexConjugate InnerProductSpace MatrixOrder ComplexOrder
namespace ForsytheKrylov.FurtherContract
open ClassificationTarget NormalOperatorContract

def extremalPair : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (_ : IsUnit A)
  (r : ℕ → E) (p : ℕ → ℂ[X]),
  (∀ k, r k≠0) → (∀ k, (p k).degree≤1 ∧ (p k).eval 0=1 ∧
    (∀ q : ℂ[X], q.degree≤1 → q.eval 0=1 → ‖aeval A.toLinearMap (p k) (r k)‖^2 ≤ ‖aeval A.toLinearMap q (r k)‖^2) ∧
    r (k+1)=aeval A.toLinearMap (p k) (r k)) →
  let S := fun v : E => {t : ℝ | ∃ z : spectrum ℂ A, z.val.re=t ∧ P A hA.isStarNormal z v≠0}
  let T := {t : ℝ | ∃ z : spectrum ℂ A, z.val.re=t ∧ ∀ k, P A hA.isStarNormal z (r k)≠0}
  let u := fun k => ((‖r k‖⁻¹:ℝ):ℂ) • r k
  (∃ K, ∀ k≥K, r k=r K) ∨ ∃ (ρ a b : ℝ) (e o : E), 0<ρ ∧ ρ<1 ∧
    Tendsto (fun k => ‖r (k+1)‖/‖r k‖) atTop (𝓝 ρ) ∧ (∀ k, ‖r k‖ ≤ ρ^k*‖r 0‖) ∧ a<b ∧
    Tendsto (fun k => u (2*k)) atTop (𝓝 e) ∧ Tendsto (fun k => u (2*k+1)) atTop (𝓝 o) ∧
    S e = {a,b} ∧ S o = {a,b} ∧ a ∈ T ∧ b ∈ T ∧
    (((∃ t ∈ T, t<0) ∧ (∃ t ∈ T, 0<t)) →
     a<0 ∧ 0<b ∧ (∀ t ∈ T, t<0 → t≤a) ∧ (∀ t ∈ T, 0<t → b≤t))

def AlternatingMinimum : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) (hA : IsStarNormal A)
  (r : E) (s : ℕ) (p q : ℂ[X]),
  let u := aeval A.toLinearMap p r
  let best := fun (B : E →L[ℂ] E) (q : ℂ[X]) => q.degree ≤ s ∧ q.eval 0=1 ∧
    ∀ f : ℂ[X], f.degree ≤ s → f.eval 0=1 → ‖aeval B.toLinearMap q u‖^2 ≤ ‖aeval B.toLinearMap f u‖^2
  best A q → best A.adjoint (q.map (starRingEnd ℂ)) ∧ ∀ i : spectrum ℂ A,
    P A hA i (aeval A.adjoint.toLinearMap (q.map (starRingEnd ℂ)) u) =
      (p.eval (i:ℂ)*conj (q.eval (i:ℂ))) • P A hA i r ∧
    P A hA i (aeval A.toLinearMap q u) = (p.eval (i:ℂ)*q.eval (i:ℂ)) • P A hA i r

def RectangularWitness : Prop := ∀ (s n : ℕ), 4 ≤ s → s+4 ≤ n →
  let E := EuclideanSpace ℝ (Fin n)
  let Y := WithLp 2 (E × ℝ)
  ∃ B : Matrix (Fin n) (Fin n) ℝ, B.IsDiag ∧ B.PosDef ∧ ∀ normalNorm : Bool,
    ∃ (b : Y) (x : ℕ → E),
      let C : E →ₗ[ℝ] Y := (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap.comp
        ((Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (CFC.sqrt B)).toLinearMap.prod 0)
      let r := fun k => b-C (x k)
      b ∉ C.range ∧ (∀ k, RangeContract.lsCycle C s normalNorm (r k) (r (k+1))) ∧
      (∀ k, C.adjoint (r k)≠0) ∧ (¬ ∃ v, Tendsto (fun k => ‖C.adjoint (r (2*k))‖⁻¹ • C.adjoint (r (2*k))) atTop (𝓝 v)) ∧
      ∃ v : Y, v≠0 ∧ Tendsto r atTop (𝓝 v) ∧ Tendsto (fun k => ‖r k‖⁻¹ • r k) atTop (𝓝 (‖v‖⁻¹ • v))

def aff {n} (s : ℕ) (A : CMat n) (r x : CVec n) :=
  {z | ∃ c : Fin s → ℂ, z=x+∑ j, c j • (A^j.val).mulVec r}
def optimum {n} (f : CVec n → ℝ) (U : Set (CVec n)) (z : CVec n) :=
  z ∈ U ∧ ∀ v ∈ U, f z≤f v
def normW {n} (M : CMat n) (v : CVec n) :=
  Real.sqrt (inner ℂ (toLp 2 v : EuclideanSpace ℂ (Fin n)) (toLp 2 (M.mulVec v))).re

def MetricMinima : Prop := ∀ (n s : ℕ) (A M : CMat n) (_hM : M.PosDef) (b x v : CVec n),
  let S := CFC.sqrt M
  let D := S*A*S⁻¹
  (optimum (fun z => normW M (residual A b z)) (aff s A (residual A b x) x) v ↔
   optimum (fun z => length (residual D (S.mulVec b) z))
     (aff s D (residual D (S.mulVec b) (S.mulVec x)) (S.mulVec x)) (S.mulVec v)) ∧
  (A.PosDef → ∀ sol : CVec n, A.mulVec sol=b → ∀ mr : Bool,
    let B := S⁻¹*A*S⁻¹
    let d := S⁻¹.mulVec b
    B.mulVec (S.mulVec sol)=d ∧
    (optimum (fun z => if mr then length (S⁻¹.mulVec (residual A b z)) else normW A (sol-z))
       (aff s (M⁻¹*A) (M⁻¹.mulVec (residual A b x)) x) v ↔
     optimum (fun z => if mr then length (residual B d z) else normW B (S.mulVec sol-z))
       (aff s B (residual B d (S.mulVec x)) (S.mulVec x)) (S.mulVec v)))
end ForsytheKrylov.FurtherContract
