module

public import ProofProject.GeneralSquaredWeightOrbit

@[expose] public section


/-!
# Translation covariance of canonical finite orthogonal polynomials

The negative construction is naturally carried out with centred real nodes
and shifted only at the end to obtain a positive spectrum.  This file proves
that translation changes every normalized residual value by one common
nonzero scalar, and therefore leaves the squared-weight map unchanged.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

theorem generalMonicPolynomial_isMonicOfDegree
    {r : ℕ} (hr : 0 < r) (c : Fin r → ℝ) :
    IsMonicOfDegree (generalMonicPolynomial r c) r := by
  unfold generalMonicPolynomial
  apply (isMonicOfDegree_X_pow ℝ r).add_right
  have hdegree :
      (∑ j : Fin r, C (c j) * X ^ (j : ℕ)).natDegree ≤ r - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _hj
    exact (natDegree_C_mul_X_pow_le (c j) (j : ℕ)).trans
      (Nat.le_sub_one_of_lt j.isLt)
  exact hdegree.trans_lt (Nat.sub_lt hr (by omega))

/-- Evaluation of any displayed monic degree-`r` polynomial through its
lower coefficient vector. -/
theorem eval_eq_generalMonicEval_of_isMonicOfDegree
    {r : ℕ} (hr : 0 < r) {p : Polynomial ℝ}
    (hp : IsMonicOfDegree p r) (x : ℝ) :
    p.eval x = generalMonicEval r (fun j : Fin r ↦ p.coeff j) x := by
  have hdegree : p.natDegree < r + 1 := by
    rw [hp.natDegree_eq]
    omega
  have hcoeff : p.coeff r = 1 := by
    rw [← hp.natDegree_eq]
    exact hp.monic.coeff_natDegree
  unfold generalMonicEval lowerPolynomialEval
  rw [p.eval_eq_sum_range' hdegree]
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ p.coeff j * x ^ j) r]
  rw [Finset.sum_range_succ, hcoeff, one_mul]
  ring

/-- Canonical monomial orthogonality extends to every polynomial of degree
strictly below `r`. -/
theorem canonicalMonicPolynomial_orthogonal_polynomial
    {ι : Type*} [Fintype ι]
    {r : ℕ} {lam w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    {q : Polynomial ℝ} (hq : q.natDegree < r) :
    ∑ i, w i * (canonicalMonicPolynomial r lam w).eval (lam i) *
        q.eval (lam i) = 0 := by
  let d : Fin r → ℝ := fun j ↦ q.coeff j
  have heval (x : ℝ) : lowerPolynomialEval d x = q.eval x := by
    unfold lowerPolynomialEval d
    rw [q.eval_eq_sum_range' hq]
    exact Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ q.coeff j * x ^ j) r
  have horth := generalMonic_orthogonal_lowerPolynomial
    (r := r) (lam := lam) (w := w)
    (a := generalMonicCoefficients r lam w)
    (fun j ↦ generalMonicCoefficients_orthogonal r lam w hdet j) d
  simpa only [canonicalMonicPolynomial_eval, heval] using horth

/-- Translate a polynomial so that its values are preserved when every node
is translated by `L`. -/
def translatePolynomial (L : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  p.comp (X - C L)

theorem translatePolynomial_isMonicOfDegree
    {r : ℕ} {p : Polynomial ℝ} (hp : IsMonicOfDegree p r) (L : ℝ) :
    IsMonicOfDegree (translatePolynomial L p) r := by
  unfold translatePolynomial
  simpa using hp.comp one_ne_zero (isMonicOfDegree_X_sub_one L)

@[simp] theorem translatePolynomial_eval_add
    (L x : ℝ) (p : Polynomial ℝ) :
    (translatePolynomial L p).eval (x + L) = p.eval x := by
  simp [translatePolynomial, eval_comp]

/-- Translation covariance of the canonical monic orthogonal polynomial. -/
theorem canonicalMonicPolynomial_shift_eq_translate
    {ι : Type*} [Fintype ι]
    {r : ℕ} (hr : 0 < r) {lam w : ι → ℝ} (L : ℝ)
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hdetShift :
      (finiteMomentGram r (fun i ↦ lam i + L) w).det ≠ 0) :
    canonicalMonicPolynomial r (fun j ↦ lam j + L) w =
      translatePolynomial L (canonicalMonicPolynomial r lam w) := by
  let p := canonicalMonicPolynomial r lam w
  let pShift := translatePolynomial L p
  have hp : IsMonicOfDegree p r := by
    exact generalMonicPolynomial_isMonicOfDegree hr
      (generalMonicCoefficients r lam w)
  have hpShift : IsMonicOfDegree pShift r :=
    translatePolynomial_isMonicOfDegree hp L
  let a : Fin r → ℝ := fun j ↦ pShift.coeff j
  have hpShiftEval (x : ℝ) :
      pShift.eval x = generalMonicEval r a x := by
    exact eval_eq_generalMonicEval_of_isMonicOfDegree hr hpShift x
  have haorth : ∀ j : Fin r,
      ∑ k, w k * generalMonicEval r a (lam k + L) *
        (lam k + L) ^ (j : ℕ) = 0 := by
    intro j
    let q : Polynomial ℝ := (X + C L) ^ (j : ℕ)
    have hq : q.natDegree < r := by
      dsimp only [q]
      rw [(monic_X_add_C L).natDegree_pow, natDegree_X_add_C,
        Nat.mul_one]
      exact j.isLt
    have horth := canonicalMonicPolynomial_orthogonal_polynomial hdet hq
    calc
      (∑ k, w k * generalMonicEval r a (lam k + L) *
          (lam k + L) ^ (j : ℕ)) =
          ∑ k, w k * p.eval (lam k) * q.eval (lam k) := by
        apply Finset.sum_congr rfl
        intro k _hk
        rw [← hpShiftEval, show pShift.eval (lam k + L) = p.eval (lam k) by
          exact translatePolynomial_eval_add L (lam k) p]
        simp [q]
      _ = 0 := horth
  have ha : a = generalMonicCoefficients r (fun j ↦ lam j + L) w :=
    generalMonicCoefficients_eq_of_orthogonal hdetShift haorth
  apply Polynomial.funext
  intro x
  rw [canonicalMonicPolynomial_eval, ← ha]
  exact (hpShiftEval x).symm

/-- Translation covariance at every support node for the canonical monic
orthogonal polynomial. -/
theorem canonicalMonicPolynomial_eval_add_shift
    {ι : Type*} [Fintype ι]
    {r : ℕ} (hr : 0 < r) {lam w : ι → ℝ} (L : ℝ)
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hdetShift :
      (finiteMomentGram r (fun i ↦ lam i + L) w).det ≠ 0)
    (i : ι) :
    (canonicalMonicPolynomial r (fun j ↦ lam j + L) w).eval
        (lam i + L) =
      (canonicalMonicPolynomial r lam w).eval (lam i) := by
  rw [canonicalMonicPolynomial_shift_eq_translate hr L hdet hdetShift]
  exact translatePolynomial_eval_add L (lam i)
    (canonicalMonicPolynomial r lam w)

end

end ProofProject
