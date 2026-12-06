module
public import Krylov.MatrixCycles
public import Krylov.NormalProjection

/-! The affine matrix formulation and the polynomial residual iteration in Euclidean space. -/
@[expose] public section
noncomputable section
open Matrix Polynomial WithLp
open scoped BigOperators InnerProductSpace
namespace ForsytheKrylov.MatrixOperator
open ClassificationTarget
abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)
def embed {n : ℕ} (r : CVec n) : Space n := toLp 2 r
def op {n : ℕ} (A : CMat n) : Space n →L[ℂ] Space n := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A

theorem norm_embed {n : ℕ} (r : CVec n) : ‖embed r‖ = length r := by
  simp [EuclideanSpace.norm_eq, embed, length, Complex.sq_norm]

private def rep {n : ℕ} : CMat n →ₐ[ℂ] Module.End ℂ (Space n) where
  toFun A := (op A).toLinearMap
  map_one' := by change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (1 : CMat n)).toLinearMap = _; rw [map_one]; rfl
  map_zero' := by change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (0 : CMat n)).toLinearMap = _; rw [map_zero]; rfl
  map_mul' A B := by change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A*B)).toLinearMap = _; rw [map_mul]; rfl
  map_add' A B := by change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A+B)).toLinearMap = _; rw [map_add]; rfl
  commutes' c := by
    change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (algebraMap ℂ (CMat n) c)).toLinearMap = _
    rw [AlgHomClass.commutes]
    rfl

theorem action {n : ℕ} (A : CMat n) (g : ℂ[X]) (r : CVec n) :
    aeval (op A).toLinearMap g (embed r) = embed ((aeval A g).mulVec r) := by
  change aeval (rep A) g _ = _
  rw [Polynomial.aeval_algHom_apply]
  exact Matrix.toEuclideanCLM_toLp _ _

theorem run {n s : ℕ} (A : CMat n) (b : CVec n) (x : ℕ → CVec n)
    (h : mrRun s A b x) (hne : ∀ k, residual A b (x k) ≠ 0) :
    ∃ p : ℕ → ℂ[X], NormalProjection.IsRun (op A).toLinearMap s
      (fun k => embed (residual A b (x k))) p := by
  obtain ⟨p,hp⟩ := MatrixCycles.polynomialRun A b x h hne
  refine ⟨p,fun k => ⟨Polynomial.natDegree_le_iff_degree_le.mp (hp k).1,(hp k).2.1,?_,?_⟩⟩
  · intro g hd hg
    rw [action,action,norm_embed,norm_embed]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((hp k).2.2.1 g (Polynomial.natDegree_le_iff_degree_le.mpr hd) hg) _
  · rw [action]
    exact congrArg embed (hp k).2.2.2

theorem selfAdjoint {n : ℕ} {A : CMat n} (hA : A.IsHermitian) : IsSelfAdjoint (op A) := by
  change star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) = _
  rw [← map_star, Matrix.isHermitian_iff_isSelfAdjoint.mp hA]
  rfl

theorem invertible {n : ℕ} {A : CMat n} (hA : IsUnit A.det) : IsUnit (op A) :=
  ((Matrix.isUnit_iff_isUnit_det A).mpr hA).map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))

theorem inner_embed {n : ℕ} (v r : CVec n) :
    inner ℂ (embed v) (embed r) = ∑ i, star (v i) * r i := by
  simp [embed, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

end ForsytheKrylov.MatrixOperator
