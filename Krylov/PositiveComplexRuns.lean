module
public import Krylov.PositiveComplexRunsContract
public import Krylov.PositiveComplexTransfer

/-! Uniqueness of the GMRES residual on complex affine Krylov spaces
compares runs with independent right-hand sides and initial iterates. -/
@[expose] public section
noncomputable section
open Polynomial Matrix
open scoped BigOperators MatrixOrder ComplexOrder
namespace ForsytheKrylov.PositiveComplexRuns
open ClassificationTarget MatrixOperator MatrixCycles PositiveComplexTransfer
variable {n s : ℕ}

private theorem one_cycle (A : CMat n) (b : CVec n) (x : ℕ → CVec n)
    (h : mrRun s A b x) (k : ℕ) (hn : residual A b (x k) ≠ 0) :
    ∃ p : ℂ[X], p.natDegree ≤ s ∧ p.eval 0=1 ∧
      residual A b (x (k+1)) = (aeval A p).mulVec (residual A b (x k)) ∧
      ∀ q : ℂ[X], q.natDegree ≤ s → q.eval 0=1 →
        length (residual A b (x (k+1))) ≤ length ((aeval A q).mulVec (residual A b (x k))) := by
  obtain ⟨⟨c,hc⟩,hm⟩ := h k hn
  refine ⟨poly c,poly_degree c,poly_origin c,(congrArg (residual A b) hc).trans (MatrixCycles.action A b (x k) c),?_⟩
  intro q hd hq
  obtain ⟨a,rfl⟩ := represent q hq hd
  rw [←MatrixCycles.action]
  exact hm _ ⟨a,rfl⟩

private theorem next_unique (A : CMat n) (b d : CVec n) (x z : ℕ → CVec n)
    (hx : mrRun s A b x) (hz : mrRun s A d z) (k : ℕ)
    (eq : residual A b (x k)=residual A d (z k)) (nz : residual A d (z k)≠0) :
    residual A b (x (k+1)) = residual A d (z (k+1)) := by
  obtain ⟨p,dp,np,vp,mp⟩ := one_cycle _ _ _ hx k (eq ▸ nz)
  obtain ⟨q,dq,nq,vq,mq⟩ := one_cycle _ _ _ hz k nz
  rw [eq] at vp mp
  let mid := C (2:ℂ)⁻¹*(p+q)
  have deg : mid.natDegree ≤ s := (natDegree_C_mul_le ..).trans
    ((natDegree_add_le ..).trans (max_le dp dq))
  have val : mid.eval 0=1 := by norm_num [mid,np,nq]
  let v := embed (residual A b (x (k+1)))
  let w := embed (residual A d (z (k+1)))
  have middle : embed ((aeval A mid).mulVec (residual A d (z k))) = (2:ℝ)⁻¹ • (v+w) := by
    simp only [mid,map_mul,map_add,aeval_C,Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mulVec, Matrix.add_mulVec]
    rw [←vp,←vq]
    ext i
    simp [v,w,embed,Complex.real_smul]
  have hv := mp mid deg val
  have hw := mq mid deg val
  rw [←norm_embed,←norm_embed,middle,norm_smul] at hv hw
  change ‖v‖ ≤ ‖(2:ℝ)⁻¹‖*‖v+w‖ at hv
  change ‖w‖ ≤ ‖(2:ℝ)⁻¹‖*‖v+w‖ at hw
  norm_num at hv hw
  have hp := parallelogram_law_with_norm ℝ v w
  have hzero : v-w=0 := norm_eq_zero.mp (by
    nlinarith [norm_nonneg (v-w),sq_le_sq' (by linarith [norm_nonneg v,norm_nonneg (v+w)]) hv,
      sq_le_sq' (by linarith [norm_nonneg w,norm_nonneg (v+w)]) hw])
  exact congrArg WithLp.ofLp (sub_eq_zero.mp hzero)

theorem independentRuns : PositiveComplexRunsContract.IndependentRuns := by
  intro n s A ha b d x z hx hz u r start
  let S := CFC.sqrt A
  let T := S⁻¹
  obtain ⟨_,_,comm,_⟩ := inverse_root A ha
  have su := FixedMetric.sqrt_unit A ha
  have det := (Matrix.isUnit_iff_isUnit_det S).mp su
  have left (v : CVec n) : T.mulVec (S.mulVec v)=v := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ det,Matrix.one_mulVec]
  have right (v : CVec n) : S.mulVec (T.mulVec v)=v := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ det,Matrix.one_mulVec]
  have run := (cg_iff_mr A ha b x).mp hx
  let tr k := residual A (T.mulVec b) (T.mulVec (x k))
  have step (k) : tr k=T.mulVec (u k) := residual_commute A T comm b (x k)
  have eq : ∀ k,(∀ j < k,r j≠0) → tr k=r k := by
    intro k
    induction k with
    | zero => intro _; rw [step,start]; exact left _
    | succ k ih =>
      intro h
      exact next_unique A _ _ _ _ run hz k (ih (fun j hj => h j (by omega))) (h k (by omega))
  intro k hk
  have out : u k=S.mulVec (r k) := by rw [←eq k hk,step,right]
  refine ⟨out,?_⟩
  rw [out]
  exact ⟨fun h => Matrix.mulVec_injective_of_isUnit su (by simpa using h),fun h => by simp [h]⟩

end ForsytheKrylov.PositiveComplexRuns
