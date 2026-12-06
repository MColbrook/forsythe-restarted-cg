module
public import Krylov.MatrixOperator

/-! Polynomial Krylov residuals for a fixed change of inner product
and the split operator for a fixed Hermitian positive definite preconditioner. -/
@[expose] public section
noncomputable section
open Polynomial Matrix Filter
open scoped BigOperators Topology InnerProductSpace MatrixOrder ComplexOrder
namespace ForsytheKrylov.FixedMetric
open MatrixOperator ClassificationTarget
variable {n : ℕ}

theorem sqrt_unit (W : CMat n) (hW : W.PosDef) : IsUnit (CFC.sqrt W) :=
  (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    (by rw [CFC.sq_sqrt W hW.posSemidef.nonneg]; exact hW.isUnit)

theorem intertwine_poly {S A B : CMat n} (h : SemiconjBy S A B) (p : ℂ[X]) :
    SemiconjBy S (aeval A p) (aeval B p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    change _ * (_+_) = (_+_)*_
    rw [mul_add,add_mul,hp.eq,hq.eq]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,aeval_C,aeval_X]
    exact SemiconjBy.mul_right ((Algebra.commutes a S).symm : SemiconjBy S _ _) (h.pow_right k)

def weightedNorm (W : CMat n) (v : CVec n) :=
  Real.sqrt (inner ℂ (embed v) (op W (embed v))).re

theorem sqrt_hermitian (W : CMat n) : (CFC.sqrt W).IsHermitian := by
  simpa only [sub_zero] using (Matrix.PosSemidef.isHermitian (CFC.sqrt_nonneg W))

theorem weight_norm (W : CMat n) (hW : W.PosDef) (v : CVec n) :
    weightedNorm W v = length ((CFC.sqrt W).mulVec v) := by
  let S := CFC.sqrt W
  have hsa : (op S).adjoint = op S := MatrixOperator.selfAdjoint (sqrt_hermitian W)
  have hW' : op W (embed v) = op S (op S (embed v)) := by
    change Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) W _ = _
    have hh : S*S = W := by simpa only [pow_two] using CFC.sq_sqrt W hW.posSemidef.nonneg
    rw [← hh, map_mul]; rfl
  rw [weightedNorm,hW',← hsa,ContinuousLinearMap.adjoint_inner_right,hsa]
  change Real.sqrt (RCLike.re (inner ℂ (op S (embed v)) (op S (embed v)))) = _
  rw [← norm_sq_eq_re_inner,Real.sqrt_sq (norm_nonneg _),← norm_embed]
  rfl

theorem weighted_conjugacy (A W : CMat n) (hW : W.PosDef) (h : W*A=Aᴴ*W) :
    let S := CFC.sqrt W
    let B := S*A*S⁻¹
    B.IsHermitian ∧ ∀ (v : CVec n) (p : ℂ[X]),
      weightedNorm W ((aeval A p).mulVec v) = length ((aeval B p).mulVec (S.mulVec v)) := by
  intro S B
  have hu := (Matrix.isUnit_iff_isUnit_det S).mp (sqrt_unit W hW)
  have hi := Matrix.nonsing_inv_mul S hu
  have hj := Matrix.mul_nonsing_inv S hu
  have hs : Sᴴ=S := sqrt_hermitian W
  have hs2 : S*S=W := by simpa only [pow_two] using CFC.sq_sqrt W hW.posSemidef.nonneg
  have hb : SemiconjBy S A B := by change S*A=(S*A*S⁻¹)*S; rw [mul_assoc,hi,mul_one]
  constructor
  · change (S*A*S⁻¹)ᴴ = S*A*S⁻¹
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_nonsing_inv,hs]
    calc
      _ = S⁻¹ * ((Aᴴ*W)*S⁻¹) := by rw [← hs2]; simp only [mul_assoc,hj,mul_one]
      _ = S⁻¹ * ((W*A)*S⁻¹) := by rw [h]
      _ = _ := by rw [← hs2]; simp only [← mul_assoc,hi,one_mul]
  · intro v p
    rw [weight_norm W hW, Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,(intertwine_poly hb p).eq]

theorem split (A M : CMat n) (hM : M.PosDef) (hA : A.PosDef) :
    let S := CFC.sqrt M
    let B := S⁻¹*A*S⁻¹
    B.PosDef ∧ (∀ b x : CVec n, residual B (S⁻¹.mulVec b) (S.mulVec x) =
      S⁻¹.mulVec (residual A b x)) ∧ SemiconjBy S (M⁻¹*A) B := by
  intro S B
  have hu := (Matrix.isUnit_iff_isUnit_det S).mp (sqrt_unit M hM)
  have hi := Matrix.nonsing_inv_mul S hu
  have hj := Matrix.mul_nonsing_inv S hu
  have hsa : Sᴴ = S := sqrt_hermitian M
  have hinv : (S⁻¹)ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv,hsa]
  have hs2 : S*S=M := by simpa only [pow_two] using CFC.sq_sqrt M hM.posSemidef.nonneg
  refine ⟨?_,?_,?_⟩
  · have hp := hA.conjTranspose_mul_mul_same (B:=S⁻¹)
    have inj : Function.Injective S⁻¹.mulVec := fun u v huv => by simpa only [Matrix.mulVec_mulVec,hj,Matrix.one_mulVec] using congrArg S.mulVec huv
    simpa only [hinv] using hp inj
  · intro b x
    change S⁻¹.mulVec b - B.mulVec (S.mulVec x) = S⁻¹.mulVec (b-A.mulVec x)
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    simp [B,mul_assoc,hi]
  · change S*(M⁻¹*A)=(S⁻¹*A*S⁻¹)*S
    rw [← hs2, Matrix.mul_inv_rev,← mul_assoc S,← mul_assoc S _ _,hj,one_mul,mul_assoc _ S⁻¹ S,hi,mul_one]

end ForsytheKrylov.FixedMetric
