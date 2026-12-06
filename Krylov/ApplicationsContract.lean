module
public import Krylov.AuxContract
public import Krylov.ClassificationTarget

/-! Independent statements for cyclic GMRES, residual minimisation and fixed metrics. -/
@[expose] public section
noncomputable section
open Polynomial Filter Matrix WithLp
open scoped BigOperators Topology InnerProductSpace MatrixOrder ComplexOrder
namespace KrylovTheorems
open ForsytheKrylov.ClassificationTarget

abbrev RSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)
def tensorRun {n : ℕ} (d : ℕ) [NeZero d] (s : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ → ZMod d → RSpace n) : Prop :=
  let R := (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) (B ^ ((d : ℝ)⁻¹))).toLinearMap
  let A : (ZMod d → RSpace n) →ₗ[ℝ] (ZMod d → RSpace n) :=
    { toFun := fun x j => R (x (j-1)), map_add' := by intro x y; ext j; simp,
      map_smul' := by intro c x; ext j; simp }
  ∀ k, least (krylov A (r k) s) (fun w => ∑ j, ‖w j‖^2) (r (k+1))

def blockDirection {n d : ℕ} [NeZero d] (v : ZMod d → RSpace n) :=
  (Real.sqrt (∑ j, ‖v j‖^2))⁻¹ • v

def CyclicThreshold : Prop := ∀ (d : ℕ) [NeZero d] (s : ℕ),
  (s < 4*d → ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ), B.PosDef →
    ∀ (u : RSpace n) (r : ℕ → ZMod d → RSpace n), (∀ j, r 0 j = if j=0 then u else 0) →
    tensorRun d s B r → (∃ k, r k = 0) ∨ ∀ j : Fin 2, ∃ w,
      Tendsto (fun k => blockDirection (r (2*k+j.val))) atTop (𝓝 w)) ∧
  (4*d ≤ s →
    let n := s/d+4
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (u : RSpace n) (r : ℕ → ZMod d → RSpace n), B.PosDef ∧
      (∀ j, r 0 j = if j=0 then u else 0) ∧ tensorRun d s B r ∧ (∀ k, r k ≠ 0) ∧
      ¬ ∃ w, Tendsto (fun k => blockDirection (r (2*k))) atTop (𝓝 w))

def RichardsonEndpoints : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : E →ₗ[ℝ] E)
    (s : ℕ) (_ : 1 ≤ s) (r u : ℕ → E), r 0 = u 0 →
    let M := 1-A
    let candidates := fun k => {w | ∃ β : Fin s → ℝ,
      w = (M^s) (r k) + ∑ j, β j • ((M^s) (r k) - (M^j.val) (r k))}
    (∀ k, least (candidates k) (fun v => ‖v‖^2) (r (k+1))) →
    (∀ k, least (krylov A (u k) s) (fun v => ‖v‖^2) (u (k+1))) → ∀ k, r k=u k

def FixedMetrics : Prop := ∀ (n : ℕ) (A W : CMat n) (_ : W.PosDef),
  let S := CFC.sqrt W
  let E := fun (v : CVec n) => (toLp 2 v : EuclideanSpace ℂ (Fin n))
  let weight := fun (v : CVec n) => Real.sqrt (inner ℂ (E v) (E (W.mulVec v))).re
  (W*A=Aᴴ*W → (S*A*S⁻¹).IsHermitian ∧ ∀ (v : CVec n) (p : ℂ[X]),
    weight ((aeval A p).mulVec v) = length ((aeval (S*A*S⁻¹) p).mulVec (S.mulVec v))) ∧
  (A.PosDef → (S⁻¹*A*S⁻¹).PosDef ∧
    (∀ b x : CVec n, residual (S⁻¹*A*S⁻¹) (S⁻¹.mulVec b) (S.mulVec x) = S⁻¹.mulVec (residual A b x)) ∧
    S*(W⁻¹*A)=(S⁻¹*A*S⁻¹)*S)

def DirectionEquivalence : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E ≃L[ℝ] F) (r : ℕ → E), (∀ k, r k ≠ 0) →
    ((∃ y, Tendsto (fun k => ‖T (r k)‖⁻¹ • T (r k)) atTop (𝓝 y)) ↔
      ∃ y, Tendsto (fun k => ‖r k‖⁻¹ • r k) atTop (𝓝 y))

end KrylovTheorems
