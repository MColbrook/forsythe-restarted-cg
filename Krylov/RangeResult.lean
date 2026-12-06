module
public import Krylov.RangeContract
public import Krylov.SingularFinish
public import Krylov.MinAres
public import Krylov.LeastSquaresCycles
public import Krylov.CircleDrift
@[expose] public section
noncomputable section
open Filter Polynomial
open scoped Topology
namespace ForsytheKrylov.RangeResult
open RangeContract
theorem shortOne : ShortHermitian 1 := by
  intro n A b x hA h
  apply SingularRange.complete A b x hA _ h
  intro I _ t y p ht hn hr
  obtain ⟨u,v,hu,hv,_⟩ := Hermitian.one_parity_and_pair ht hn hr
  exact ⟨u,v,hu,hv⟩

theorem shortTwo : ShortHermitian 2 := by
  intro n A b x hA h
  apply SingularRange.complete A b x hA _ h
  intro I _ t y p ht hn hr
  exact Hermitian.two_parity ht hn hr

theorem minAres : RangeContract.MinAres := by
  intro E _ _ _ A hA s p r b x u
  refine ⟨?_,KrylovAnalysis.MinAres.commute A p r,
    KrylovAnalysis.MinAres.recover A hA r,KrylovAnalysis.MinAres.fixed A b x⟩
  simp only [u,KrylovAnalysis.MinAres.commute]

theorem circlePhase : CirclePhase := by
  intro N hN q hq hq' x a nominal actual
  obtain ⟨h1,h2⟩ := KrylovAnalysis.CircleDrift.phases N hN q hq hq' x
  exact ⟨h1,fun k t => (KrylovAnalysis.CircleDrift.local_error (a k) t).2,h2⟩

open KrylovAnalysis.LeastSquares
variable {𝕜 : Type} [RCLike 𝕜] {E F : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
private theorem normal_pow (C : E →ₗ[𝕜] F) (v : C.adjoint.range) (j : ℕ) :
    ((((normal C).toLinearMap^j) v):E) = ((C.adjoint.comp C)^j) (v:E) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    rw [LinearEquiv.coe_coe,normal_action,ih]; rfl

theorem correct (C : E →ₗ[𝕜] F) (s : ℕ) (r : F) (v : E) :
    v ∈ candidates C s r ↔ ∃ w ∈ corrections C r s, (w:E)=v := by
  classical
  let B := (normal C).toLinearMap
  have he (α : Fin s → 𝕜) :
      ((∑ j, α j • (B^j.val) (g C r) : C.adjoint.range):E)
        = ∑ j, α j • (((C.adjoint.comp C)^j.val) (C.adjoint r)) := by
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,B,normal_pow]; rfl
  constructor
  · rintro ⟨α,rfl⟩
    exact ⟨_,⟨α,rfl⟩,he α⟩
  · rintro ⟨w,⟨α,rfl⟩,rfl⟩
    exact ⟨α,he α⟩

theorem toCycle (C : E →ₗ[𝕜] F) (s : ℕ) (b : Bool) (r r' : F) (hr : lsCycle C s b r r') :
    cycle C b s r r' := by
  obtain ⟨u,hu,he,hm⟩ := hr
  obtain ⟨w,hw,rfl⟩ := (correct C s r u).mp hu
  exact ⟨w,hw,he,fun v hv => hm v ((correct _ _ _ _).mpr ⟨v,hv,rfl⟩)⟩

theorem leastSquaresLimit : LeastSquaresLimit := by
  intro E F _ _ _ _ _ _ C s hs b r hr
  have runs (k) := toCycle C s b _ _ (hr k)
  obtain ⟨hz,hfull⟩ := decay C b hs r runs
  exact ⟨continuous_subtype_val.continuousAt.tendsto.comp hz,hfull⟩
end ForsytheKrylov.RangeResult
