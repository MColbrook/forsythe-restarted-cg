module
public import Krylov.ClassificationTarget

/-! Krylov corrections and normalized residual polynomials over the complex
numbers. The polynomial representation follows ProofProject.PolynomialOrbitRealization. -/
@[expose] public section
namespace ForsytheKrylov.MatrixCycles
open ClassificationTarget Polynomial Matrix
open scoped BigOperators
noncomputable section

def poly {s : ℕ} (c : Fin s → ℂ) : ℂ[X] :=
  1 - ∑ j, C (c j) * X^((j:ℕ)+1)

theorem poly_eval {s : ℕ} (c : Fin s → ℂ) (z : ℂ) :
    (poly c).eval z = 1 - ∑ j, c j * z^((j:ℕ)+1) := by
  simp [poly, eval_finsetSum]

theorem poly_origin {s : ℕ} (c : Fin s → ℂ) : (poly c).eval 0 = 1 := by simp [poly_eval]

theorem poly_degree {s : ℕ} (c : Fin s → ℂ) : (poly c).natDegree ≤ s := by
  unfold poly
  apply (natDegree_sub_le _ _).trans
  apply max_le (by simp)
  exact natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans j.isLt)

theorem represent {s : ℕ} (p : ℂ[X]) (hp : p.eval 0 = 1) (hd : p.natDegree ≤ s) :
    ∃ c : Fin s → ℂ, poly c = p := by
  let c : Fin s → ℂ := fun j ↦ -p.coeff ((j:ℕ)+1)
  refine ⟨c, Polynomial.funext fun t ↦ ?_⟩
  rw [poly_eval]
  simp only [c, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ p.coeff (k+1) * t^(k+1)) s]
  have hc : p.coeff 0 = 1 := by simpa only [coeff_zero_eq_eval_zero] using hp
  have h := congrArg (fun q : ℂ[X] ↦ q.eval t) (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd))
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at h
  rw [Finset.sum_range_succ'] at h
  simpa only [hc, pow_zero, mul_one, add_comm] using h.symm

def next {n s : ℕ} (A : CMat n) (b x : CVec n) (c : Fin s → ℂ) :=
  x + ∑ j, c j • (A^(j:ℕ)).mulVec (residual A b x)

theorem action {n s : ℕ} (A : CMat n) (b x : CVec n) (c : Fin s → ℂ) :
    residual A b (next A b x c) = (aeval A (poly c)).mulVec (residual A b x) := by
  let r := residual A b x
  have hpoly : aeval A (poly c) = 1 - ∑ j, c j • A^((j:ℕ)+1) := by
    simp [poly, Algebra.algebraMap_eq_smul_one]
  rw [hpoly, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
  have hstep (j : Fin s) : A.mulVec (c j • (A^(j:ℕ)).mulVec r) =
      (c j • A^((j:ℕ)+1)).mulVec r := by
    rw [Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, pow_succ']
  change b - A.mulVec (x + ∑ j, c j • (A^(j:ℕ)).mulVec r) = r - _
  rw [Matrix.mulVec_add, Matrix.mulVec_sum, sub_add_eq_sub_sub]
  exact congrArg (fun v ↦ r-v) (Finset.sum_congr rfl fun j _ ↦ hstep j)

/-- The affine minimum-residual criterion produces a polynomial minimizing
the true Euclidean residual norm among all admissible degree-s polynomials. -/
theorem polynomialRun {n s : ℕ} (A : CMat n) (b : CVec n) (x : ℕ → CVec n)
    (h : mrRun s A b x) (hne : ∀ k, residual A b (x k) ≠ 0) :
    ∃ p : ℕ → ℂ[X], ∀ k, (p k).natDegree ≤ s ∧ (p k).eval 0 = 1 ∧
      (∀ q : ℂ[X], q.natDegree ≤ s → q.eval 0 = 1 →
        length ((aeval A (p k)).mulVec (residual A b (x k))) ≤
        length ((aeval A q).mulVec (residual A b (x k)))) ∧
      residual A b (x (k+1)) = (aeval A (p k)).mulVec (residual A b (x k)) := by
  have hstep (k : ℕ) : ∃ c : Fin s → ℂ, x (k+1) = next A b (x k) c := (h k (hne k)).1
  choose c hc using hstep
  have hpol (k : ℕ) := (congrArg (residual A b) (hc k)).trans (action A b (x k) (c k))
  refine ⟨fun k ↦ poly (c k), fun k ↦ ⟨poly_degree _, poly_origin _, ?_, hpol k⟩⟩
  intro q hd hq
  obtain ⟨a,rfl⟩ := represent q hq hd
  rw [← hpol k, ← action]
  exact (h k (hne k)).2 _ ⟨a,rfl⟩

end
end ForsytheKrylov.MatrixCycles
