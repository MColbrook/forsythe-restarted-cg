module
public import Krylov.ArnoldiContract

/-! # Affine changes of operator in monic Arnoldi minimisation -/
@[expose] public section
noncomputable section
open Polynomial
open scoped ComplexConjugate
namespace ForsytheKrylov.Arnoldi
open ArnoldiContract
def transform {𝕜 : Type*} [Field 𝕜] (a b : 𝕜) (p : 𝕜[X]) :=
  Polynomial.taylor (-a) (p.scaleRoots b)

theorem transform_monic {𝕜 : Type*} [Field 𝕜] (a b : 𝕜) {p : 𝕜[X]} (hp : p.Monic) :
    (transform a b p).Monic := by
  simpa only [transform,Monic,leadingCoeff_taylor] using (monic_scaleRoots_iff b).mpr hp

theorem transform_degree {𝕜 : Type*} [Field 𝕜] (a b : 𝕜) (p : 𝕜[X]) :
    (transform a b p).natDegree = p.natDegree := by simp [transform,natDegree_scaleRoots]

theorem transform_eval {𝕜 : Type*} [Field 𝕜] (a b t : 𝕜) (p : 𝕜[X]) :
    (transform a b p).eval (a+b*t) = b^p.natDegree * p.eval t := by
  simp only [transform,taylor_apply,eval_comp,eval_add,eval_X,eval_C]
  rw [show a+b*t+ -a=b*t by ring,scaleRoots_eval_mul]

theorem transform_inverse {𝕜 : Type*} [Field 𝕜] [Infinite 𝕜] (a b : 𝕜) (hb : b ≠ 0) (p : 𝕜[X]) :
    transform a b (transform (-a/b) b⁻¹ p) = p := by
  apply Polynomial.funext; intro t
  obtain ⟨u,rfl⟩ : ∃ u : 𝕜, a+b*u=t := ⟨(t-a)/b,by field_simp; ring⟩
  rw [transform_eval,transform_degree]
  have h : -a/b+b⁻¹*(a+b*u) = u := by field_simp; ring
  conv_lhs => enter [2,1]; rw [←h]
  rw [transform_eval, inv_pow,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hb),one_mul]

theorem transform_aeval {𝕜 T : Type*} [Field 𝕜] [Ring T] [Algebra 𝕜 T]
    (a b : 𝕜) (D : T) (p : 𝕜[X]) :
    aeval (algebraMap 𝕜 T a + b • D) (transform a b p) =
      (b^p.natDegree) • aeval D p := by
  rw [transform,taylor_apply,aeval_comp,aeval_add,aeval_X,aeval_C,map_neg,add_right_comm,add_neg_cancel,zero_add]
  simp only [Algebra.smul_def,map_pow,aeval_def]
  exact scaleRoots_eval₂_mul_of_commute (algebraMap 𝕜 T) D b (Algebra.commutes ..) (fun _ _ ↦ Algebra.commutes ..)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem vec (a b : ℂ) (D : E →ₗ[ℂ] E) (p : ℂ[X]) (v : E) :
    aeval (shifted a b D) (transform a b p) v = b^p.natDegree • aeval D p v := by
  exact congrArg (fun L : E →ₗ[ℂ] E ↦ L v) (transform_aeval a b D p)

theorem minimum {s : ℕ} (a b : ℂ) (hb : b ≠ 0) {D : E →ₗ[ℂ] E} {v : E} {p : ℂ[X]}
    (h : monicMinimum s D v p) (c : ℂ) :
    monicMinimum s (shifted a b D) (c • v) (transform a b p) := by
  refine ⟨transform_monic a b h.1,(transform_degree ..).trans h.2.1,?_⟩
  intro q hq hd
  let Q := transform (-a/b) b⁻¹ q
  have hQ := transform_inverse a b hb q
  have hqD : Q.natDegree = s := (transform_degree ..).trans hd
  have hle := h.2.2 Q (transform_monic _ _ hq) hqD
  have he (f : ℂ[X]) : ‖aeval (shifted a b D) (transform a b f) (c • v)‖ =
      ‖c‖*‖b^f.natDegree‖*‖aeval D f v‖ := by
    rw [map_smul,vec,norm_smul,norm_smul,mul_assoc]
  rw [←hQ,he,he,h.2.1,hqD]
  exact mul_le_mul_of_nonneg_left hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem normalize_smul (c : ℂ) (v : E) :
    ArnoldiContract.normalize (c • v) = (c/(‖c‖ : ℝ)) • ArnoldiContract.normalize v := by
  simp only [ArnoldiContract.normalize,norm_smul,mul_inv_rev,Complex.ofReal_mul,Complex.ofReal_inv,smul_smul]
  congr 1; ring

theorem affineCross : ArnoldiContract.AffineCross := by
  intro E _ _ _ D hD a b hb s v p A hr
  let a' (k : ℕ) := if Even k then a else star a
  let b' (k : ℕ) := if Even k then b else star b
  let Q (k : ℕ) := transform (a' k) (b' k) (p k)
  let u : ℂ := b/(‖b‖ : ℝ)
  have hu : ‖u‖ = 1 := by simp [u,hb]
  have hconj : (star b : ℂ)/(‖b‖ : ℝ) * u = 1 := by
    have heq : (star u : ℂ)*u = 1 := by
      change (conj u)*u = 1
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; norm_num
    simpa [u] using heq
  have op (k : ℕ) : (if Even k then A.toLinearMap else (star A).toLinearMap) =
      shifted (a' k) (b' k) D.toLinearMap := by
    by_cases hk : Even k
    · simp [hk,A,a',b',shifted]; rfl
    · simp [hk,A,a',b',shifted,star_add,star_smul,hD.star_eq]; rfl
  have hnon k : b' k ≠ 0 := by by_cases h : Even k <;> simp [b',h,hb]
  have hnφ (k) : ‖phase b s k‖ = 1 := by
    by_cases h : Even k <;> simp [phase,h,←show u=b/(‖b‖:ℝ) from rfl,hu]
  have hstep k : (b' k)^s/(‖(b' k)^s‖ : ℝ)*phase b s k = phase b s (k+1) := by
    rw [norm_pow,Complex.ofReal_pow,←div_pow]
    by_cases h : Even k
    · simp [phase,b',h,Nat.even_add_one]
    · simp only [phase,b',h,ite_false,Nat.even_add_one,not_false_eq_true,ite_true,norm_star]
      rw [← mul_pow,hconj,one_pow]
  refine ⟨Q,fun k ↦ ?_,fun k t ↦ (transform_eval _ _ t _).trans (by rw [(hr k).1.2.1])⟩
  dsimp only
  rw [op]
  refine ⟨minimum _ _ (hnon k) (hr k).1 _,?_⟩
  rw [map_smul,show aeval (shifted (a' k) (b' k) D.toLinearMap) (Q k) (v k) =
      b' k^(p k).natDegree • aeval D.toLinearMap (p k) (v k) from vec ..,
    (hr k).1.2.1,normalize_smul,normalize_smul,hnφ,Complex.ofReal_one,div_one,smul_smul,
    mul_comm (phase _ _ _),hstep,←(hr k).2]

end ForsytheKrylov.Arnoldi
