module

public import ProofProject.DiagonalRealization

@[expose] public section


/-!
# Polynomial-orbit interface for diagonal restarted CG

The quartic construction naturally describes a block by a polynomial `p` of
degree at most the restart length with `p(0) = 1`.  The lower-level diagonal
realization module uses the coefficients of the corresponding Krylov
correction.  This file proves that the two descriptions are equivalent and
provides orbit-level wrappers accepting the polynomial description directly.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

open Polynomial

/-- Every real polynomial of degree at most `s` and constant coefficient one
is the residual polynomial of a displayed `s`-term Krylov correction. -/
theorem exists_krylovResidualPolynomial_eq
    {s : ℕ} (p : Polynomial ℝ) (hp0 : p.eval 0 = 1)
    (hdeg : p.natDegree ≤ s) :
    ∃ c : Fin s → ℝ, krylovResidualPolynomial c = p := by
  classical
  let c : Fin s → ℝ := fun j ↦ -p.coeff ((j : ℕ) + 1)
  refine ⟨c, ?_⟩
  apply Polynomial.funext
  intro t
  rw [krylovResidualPolynomial_eval]
  simp only [c, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ p.coeff (k + 1) * t ^ (k + 1)) s]
  have hpcoeff0 : p.coeff 0 = 1 := by
    simpa only [coeff_zero_eq_eval_zero] using hp0
  have hrepr := congrArg (fun q : Polynomial ℝ ↦ q.eval t)
    (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg))
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at hrepr
  rw [Finset.sum_range_succ'] at hrepr
  simpa only [hpcoeff0, pow_zero, mul_one, add_comm] using hrepr.symm

/-- Choose the Krylov-correction coefficients represented by a normalized
degree-`s` residual polynomial. -/
def krylovCoefficientsOfPolynomial {s : ℕ} (p : Polynomial ℝ)
    (hp0 : p.eval 0 = 1) (hdeg : p.natDegree ≤ s) : Fin s → ℝ :=
  Classical.choose (exists_krylovResidualPolynomial_eq p hp0 hdeg)

theorem krylovResidualPolynomial_coefficientsOfPolynomial
    {s : ℕ} (p : Polynomial ℝ) (hp0 : p.eval 0 = 1)
    (hdeg : p.natDegree ≤ s) :
    krylovResidualPolynomial (krylovCoefficientsOfPolynomial p hp0 hdeg) = p :=
  Classical.choose_spec (exists_krylovResidualPolynomial_eq p hp0 hdeg)

/-- A residual orbit described by normalized degree-`s` polynomials on a
positive diagonal spectrum is realized by exact restarted CG. -/
theorem exists_restartedCGTrajectory_diagonal_of_polynomial_sequence
    {n s : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (b : RealVector n) (r : ℕ → RealVector n)
    (p : ℕ → Polynomial ℝ)
    (hp0 : ∀ k, (p k).eval 0 = 1)
    (hdeg : ∀ k, (p k).natDegree ≤ s)
    (hstep : ∀ k i, r (k + 1) i = (p k).eval (lam i) * r k i)
    (hmom : ∀ k (j : Fin s),
      ∑ i : Fin n, r (k + 1) i * r k i * lam i ^ (j : ℕ) = 0) :
    ∃ x : ℕ → RealVector n,
      (∀ k, residual (Matrix.diagonal lam) b (x k) = r k) ∧
      IsRestartedCGTrajectory s (Matrix.diagonal lam) b (x 0) x := by
  let c : ℕ → Fin s → ℝ := fun k ↦
    krylovCoefficientsOfPolynomial (p k) (hp0 k) (hdeg k)
  apply exists_restartedCGTrajectory_diagonal_of_residual_polynomial_orbit
    hlam b r c
  · intro k i
    rw [krylovResidualPolynomial_coefficientsOfPolynomial]
    exact hstep k i
  · exact hmom

/-- The preceding polynomial realization is never terminating when every
residual has an active coordinate. -/
theorem exists_neverTerminating_restartedCGTrajectory_diagonal_of_polynomial_sequence
    {n s : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (b : RealVector n) (r : ℕ → RealVector n)
    (p : ℕ → Polynomial ℝ)
    (hp0 : ∀ k, (p k).eval 0 = 1)
    (hdeg : ∀ k, (p k).natDegree ≤ s)
    (hstep : ∀ k i, r (k + 1) i = (p k).eval (lam i) * r k i)
    (hmom : ∀ k (j : Fin s),
      ∑ i : Fin n, r (k + 1) i * r k i * lam i ^ (j : ℕ) = 0)
    (hactive : ∀ k, ∃ i, r k i ≠ 0) :
    ∃ x : ℕ → RealVector n,
      (∀ k, residual (Matrix.diagonal lam) b (x k) = r k) ∧
      IsRestartedCGTrajectory s (Matrix.diagonal lam) b (x 0) x ∧
      NeverTerminates (Matrix.diagonal lam) b x := by
  let c : ℕ → Fin s → ℝ := fun k ↦
    krylovCoefficientsOfPolynomial (p k) (hp0 k) (hdeg k)
  apply exists_neverTerminating_restartedCGTrajectory_diagonal
    hlam b r c
  · intro k i
    rw [krylovResidualPolynomial_coefficientsOfPolynomial]
    exact hstep k i
  · exact hmom
  · exact hactive

end

end ProofProject
