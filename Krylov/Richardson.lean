module
public import Krylov.EuclideanResidual

/-! Period endpoints of alternating nonlinear GMRES for Richardson iteration.
The acceleration uses all s residuals from the current period and a new
Richardson residual, as in Yunhui He's Theorem 3.1 (doi:10.1002/nla.70065). -/
@[expose] public section
noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace KrylovAnalysis.Richardson
open Cyclic EuclideanResidual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def polynomials (A : E →ₗ[ℝ] E) (v : E) (s : ℕ) (t : ℝ) : Set E :=
  {y | ∃ p : ℝ[X], p.natDegree ≤ s ∧ p.eval t = 1 ∧ y = aeval A p v}

theorem action_sum (A : E →ₗ[ℝ] E) (v : E) (s : ℕ) (p : ℝ[X]) (hd : p.natDegree ≤ s) :
    aeval A p v = ∑ j ∈ range (s+1), p.coeff j • (A^j) v := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd),LinearMap.sum_apply]
  simp [Algebra.algebraMap_eq_smul_one]

theorem krylov (A : E →ₗ[ℝ] E) (v : E) (s : ℕ) :
    polynomials A v s 0 = attainable A v s := by
  ext w
  rw [attainable_iff]
  constructor
  · rintro ⟨p,hd,h0,rfl⟩
    refine ⟨fun j => p.coeff (j+1),?_⟩
    rw [action_sum A v s p hd,sum_range_succ',coeff_zero_eq_eval_zero,h0]
    simp [add_comm]
  · rintro ⟨c,rfl⟩
    let p : ℝ[X] := 1+∑ j ∈ range s, C (c j)*X^(j+1)
    refine ⟨p,?_,?_,?_⟩
    · apply (natDegree_add_le ..).trans
      apply max_le (by simp)
      exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
        (natDegree_C_mul_le ..).trans ((natDegree_X_pow_le _).trans (mem_range.mp hi))
    · simp [p,eval_finsetSum]
    · simp [p,LinearMap.sum_apply,Algebra.algebraMap_eq_smul_one]

def reflected (p : ℝ[X]) := p.comp (1-X)

theorem reflected_degree (p : ℝ[X]) : (reflected p).natDegree ≤ p.natDegree := by
  rw [reflected,natDegree_comp]
  have h : (1-X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left p.natDegree h

theorem change_operator (A : E →ₗ[ℝ] E) (v : E) (s : ℕ) :
    polynomials (1-A) v s 1 = polynomials A v s 0 := by
  ext w
  constructor <;> rintro ⟨p,hd,hp,rfl⟩ <;> refine ⟨reflected p,(reflected_degree _).trans hd,?_,?_⟩
  · simpa [reflected,eval_comp] using hp
  · simp [reflected, aeval_comp]
  · simpa [reflected,eval_comp] using hp
  · simp [reflected, aeval_comp]

/-- After s-1 unaccelerated Richardson steps the final step combines the
Richardson images of orders 0 through s, with unrestricted acceleration coefficients. -/
def candidates (M : E →ₗ[ℝ] E) (v : E) (s : ℕ) : Set E :=
  {w | ∃ b : Fin s → ℝ, w = (M^s) v + ∑ j, b j • ((M^s) v - (M^j.val) v)}

theorem with_memory (M : E →ₗ[ℝ] E) (v : E) (s : ℕ) :
    candidates M v s = polynomials M v s 1 := by
  ext w
  constructor
  · rintro ⟨b,rfl⟩
    let p : ℝ[X] := X^s + ∑ i, C (b i) * (X^s-X^(i.val))
    refine ⟨p,?_,?_,?_⟩
    · apply (natDegree_add_le ..).trans
      apply max_le (natDegree_X_pow_le _)
      exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le ..).trans
        ((natDegree_sub_le ..).trans (max_le (natDegree_X_pow_le _) ((natDegree_X_pow_le _).trans i.isLt.le)))
    · simp [p,eval_finsetSum]
    · simp [p,LinearMap.sum_apply,Algebra.algebraMap_eq_smul_one]
  · rintro ⟨p,hd,h1,rfl⟩
    refine ⟨fun j => -p.coeff j.val,?_⟩
    have total : (∑ j ∈ range s, p.coeff j) + p.coeff s = 1 := by
      simpa [Polynomial.eval_eq_sum_range' (n:=s+1) (Nat.lt_succ_of_le hd),sum_range_succ] using h1
    rw [action_sum M v s p hd,sum_range_succ,Fin.sum_univ_eq_sum_range
      (fun j => (-p.coeff j) • ((M^s) v-(M^j) v))]
    simp only [smul_sub,neg_smul,sum_sub_distrib,sum_neg_distrib,← sum_smul]
    have hh := congrArg (fun c : ℝ => c • (M^s) v) total
    simp only [add_smul,one_smul] at hh
    linear_combination (norm := abel) hh

theorem endpoint (A : E →ₗ[ℝ] E) (v : E) (s : ℕ) :
    candidates (1-A) v s = attainable A v s := by
  rw [with_memory,change_operator,krylov]

theorem endpoint_orbits {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ[ℝ] H) (s : ℕ) (r u : ℕ → H) (initial : r 0 = u 0)
    (hr : ∀ k, isMinimum (candidates (1-A) (r k) s) (fun v => ‖v‖^2) (r (k+1)))
    (hu : ∀ k, isMinimum (attainable A (u k) s) (fun v => ‖v‖^2) (u (k+1))) :
    ∀ k, r k = u k := by
  intro k
  induction k with
  | zero => exact initial
  | succ k ih => apply unique_min A (u k) _ (hu k); simpa only [endpoint,ih] using hr k

end KrylovAnalysis.Richardson
