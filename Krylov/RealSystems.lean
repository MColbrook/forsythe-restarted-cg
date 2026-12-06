module
public import Krylov.MatrixReduction
public import Krylov.HermitianResult

/-! Real Euclidean minimum residual cycles as complex Hermitian cycles. -/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter
open scoped BigOperators Topology
namespace ForsytheKrylov.RealSystems
open ClassificationTarget
abbrev lift {n : ℕ} (v : HermitianContract.Vec n) : CVec n := fun i => (v i : ℂ)
abbrev part {n : ℕ} (v : CVec n) : HermitianContract.Vec n := fun i => (v i).re
abbrev cm {n : ℕ} (A : HermitianContract.Mat n) : CMat n := A.map Complex.ofRealHom
variable {n : ℕ}

theorem power (A : HermitianContract.Mat n) (j : ℕ) : cm A ^ j = cm (A^j) :=
  (map_pow (Complex.ofRealHom.mapMatrix (m:= Fin n)) A j).symm

theorem cast_mulVec (A : HermitianContract.Mat n) (v : HermitianContract.Vec n) : (cm A).mulVec (lift v) = lift (A.mulVec v) := by
  funext i
  exact (Complex.ofRealHom.map_mulVec A v i).symm

theorem real_mulVec (A : HermitianContract.Mat n) (v : CVec n) : part ((cm A).mulVec v) = A.mulVec (part v) := by
  funext i
  simp [part,cm, Matrix.mulVec,dotProduct,Complex.mul_re]

theorem cast_res (A : HermitianContract.Mat n) (b x : HermitianContract.Vec n) :
    residual (cm A) (lift b) (lift x) = lift (HermitianContract.res A b x) := by
  rw [ClassificationTarget.residual,cast_mulVec]
  funext i
  simp [HermitianContract.res,lift]

theorem real_res (A : HermitianContract.Mat n) (b : HermitianContract.Vec n) (x : CVec n) :
    part (residual (cm A) (lift b) x) = HermitianContract.res A b (part x) := by
  funext i
  simp [ClassificationTarget.residual, HermitianContract.res, ← real_mulVec, part]

theorem cast_norm (u : HermitianContract.Vec n) : length (lift u) = HermitianContract.length u := by
  simp [length,HermitianContract.length, dotProduct,Complex.normSq_apply]

theorem real_norm (v : CVec n) : HermitianContract.length (part v) ≤ length v := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  change (v i).re * (v i).re ≤ Complex.normSq (v i)
  rw [Complex.normSq_apply]
  nlinarith [sq_nonneg (v i).im]

theorem run {s : ℕ} (A : HermitianContract.Mat n) (b x₀ : HermitianContract.Vec n) (x : ℕ → HermitianContract.Vec n)
    (hr : HermitianContract.run s A b x₀ x (fun z => HermitianContract.length (HermitianContract.res A b z))) :
    mrRun s (cm A) (lift b) (fun k => lift (x k)) := by
  intro k hn
  rw [cast_res] at hn
  have hne : HermitianContract.res A b (x k) ≠ 0 := by intro h; exact hn (by rw [h]; rfl)
  obtain ⟨⟨a,ha⟩,hmin,_⟩ := hr.2 k hne
  dsimp only
  constructor
  · refine ⟨fun j => (a j : ℂ),?_⟩
    rw [ha,cast_res]
    funext i
    simp [power,cast_mulVec,lift,Finset.sum_apply]
  · rintro z ⟨c,hc⟩
    have hspace : part z ∈ HermitianContract.space s A (HermitianContract.res A b (x k)) (x k) := by
      refine ⟨fun j => (c j).re,?_⟩
      rw [hc,cast_res]
      funext i
      simp [power,cast_mulVec,part,lift,Finset.sum_apply,Complex.mul_re]
    rw [cast_res,cast_norm]
    exact (hmin _ hspace).trans (by dsimp only; rw [← real_res]; exact real_norm _)

theorem hermitian (A : HermitianContract.Mat n) (hA : A.PosDef) : (cm A).IsHermitian := by
  ext i j
  have h := congrFun (congrFun hA.isHermitian j) i
  simpa [Matrix.conjTranspose_apply,cm] using congrArg Complex.ofReal h.symm

theorem unit (A : HermitianContract.Mat n) (hA : A.PosDef) : IsUnit (cm A).det := by
  exact (Matrix.isUnit_iff_isUnit_det (cm A)).mp (hA.isUnit.map (Complex.ofRealHom.mapMatrix (m:=Fin n)))

theorem cast_direction (A : HermitianContract.Mat n) (b : HermitianContract.Vec n) (x : ℕ → HermitianContract.Vec n) (k : ℕ) :
    direction (residual (cm A) (lift b) (lift (x k))) = lift (HermitianContract.directions A b x k) := by
  rw [cast_res,direction,cast_norm]
  funext i
  simp [HermitianContract.directions,lift]

theorem converges {z : ℕ → HermitianContract.Vec n} {v : HermitianContract.Vec n} :
    HermitianContract.convergence z v ↔ Tendsto z atTop (𝓝 v) := by
  change ProofProject.ConvergesInEuclideanNorm z v ↔ _
  rw [ProofProject.convergesInEuclideanNorm_iff_tendsto]
  exact ⟨fun h => (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).continuousAt.tendsto.comp h,
    fun h => (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt.tendsto.comp h⟩

@[simp] theorem part_lift (v : HermitianContract.Vec n) : part (lift v) = v := rfl

theorem continuous_part : Continuous (@part n) :=
  continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)

theorem pull_good (A : HermitianContract.Mat n) (b : HermitianContract.Vec n) (x : ℕ → HermitianContract.Vec n)
    (h : good (fun k => residual (cm A) (lift b) (lift (x k)))) :
    (∃ k, HermitianContract.res A b (x k) = 0) ∨
      ∀ j : Fin 2, ∃ v, HermitianContract.convergence (fun k => HermitianContract.directions A b x (2*k+j.val)) v := by
  rcases h with ⟨k,hk⟩ | hp
  · dsimp only at hk
    rw [cast_res] at hk
    exact Or.inl ⟨k,congrArg part hk⟩
  · refine Or.inr fun j => ?_
    obtain ⟨y,hy⟩ := hp j
    refine ⟨part y,converges.mpr ?_⟩
    simpa only [Function.comp_def,cast_direction,part_lift] using continuous_part.continuousAt.tendsto.comp hy

end ForsytheKrylov.RealSystems
