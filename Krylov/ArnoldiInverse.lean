module
public import Krylov.ArnoldiInverseContract
public import Krylov.ArnoldiAffine

/-! Inverse change of variable for an arbitrary affine Arnoldi cross orbit. -/
@[expose] public section
noncomputable section
open Polynomial
open scoped ComplexConjugate
namespace ForsytheKrylov.Arnoldi
open ArnoldiContract

theorem affineCrossInverse : ArnoldiContract.AffineCrossInverse := by
  intro E _ _ _ D hD a b hb s v q A hr
  let a' (k : ℕ) := if Even k then a else star a
  let b' (k : ℕ) := if Even k then b else star b
  let p := fun k ↦ transform (-(a' k)/(b' k)) (b' k)⁻¹ (q k)
  let u := b/(‖b‖ : ℝ)
  have hu : ‖u‖=1 := by simp [u,hb]
  have hconj : (star b : ℂ)/(‖b‖ : ℝ)*u=1 := by
    have c : (conj u)*u=1 := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; norm_num
    simpa [u] using c
  have hnon k : b' k≠0 := by by_cases h : Even k <;> simp [b',h,hb]
  have hphase k : ‖phase b s k‖=1 := by
    by_cases h : Even k <;> simp [phase,h,←show u=b/(‖b‖:ℝ) from rfl,hu]
  have hstep k : (b' k)^s/(‖(b' k)^s‖ : ℝ)*phase b s k=phase b s (k+1) := by
    rw [norm_pow,Complex.ofReal_pow,←div_pow]
    by_cases h : Even k
    · simp [phase,b',h,Nat.even_add_one]
    · simp only [phase,b',h,ite_false,Nat.even_add_one,not_false_eq_true,ite_true,norm_star]
      rw [←mul_pow,hconj,one_pow]
  have op k : (if Even k then A.toLinearMap else (star A).toLinearMap)=shifted (a' k) (b' k) D.toLinearMap := by
    by_cases hk : Even k
    · simp [hk,A,a',b',shifted]; rfl
    · simp [hk,A,a',b',shifted,star_add,star_smul,hD.star_eq]; rfl
  have forward k : transform (a' k) (b' k) (p k)=q k := transform_inverse _ _ (hnon _) _
  have hpdeg k : (p k).natDegree=s := (transform_degree ..).trans (hr k).1.2.1
  have minv k : shifted (-(a' k)/(b' k)) (b' k)⁻¹ (shifted (a' k) (b' k) D.toLinearMap)=D.toLinearMap := by
    ext t
    simp only [shifted,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,smul_add,smul_smul,
      inv_mul_cancel₀ (hnon k),one_smul,←add_assoc,←add_smul]
    have hsum : -(a' k)/b' k+(b' k)⁻¹*a' k=0 := by ring
    rw [hsum,zero_smul,zero_add]
  refine ⟨p,fun k ↦ ?_,fun k t ↦ ?_⟩
  · have h := hr k
    dsimp only at h
    rw [op] at h
    have hm := minimum (-(a' k)/(b' k)) (b' k)⁻¹ (inv_ne_zero (hnon k)) h.1 (phase b s k)⁻¹
    rw [minv] at hm
    refine ⟨hm,?_⟩
    have f : aeval (shifted (a' k) (b' k) D.toLinearMap) (q k) (v k)=
        (b' k)^s • aeval D.toLinearMap (p k) (v k) := by
      rw [←forward k,vec,hpdeg]
    dsimp only
    rw [h.2,f,normalize_smul,map_smul,normalize_smul,norm_inv,hphase,inv_one,Complex.ofReal_one,div_one,smul_smul]
    congr 1
    rw [←hstep,mul_inv_rev,mul_assoc,inv_mul_cancel₀ _,mul_one]
    exact div_ne_zero (pow_ne_zero _ (hnon k))
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (pow_ne_zero _ (hnon k))))
  · change (q k).eval (a' k+b' k*t)=_
    rw [←forward k,transform_eval,hpdeg]

end ForsytheKrylov.Arnoldi
