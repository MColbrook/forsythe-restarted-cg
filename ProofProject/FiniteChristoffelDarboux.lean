module

public import ProofProject.FiniteReproducingKernel

@[expose] public section


/-!
# Finite Christoffel--Darboux identity through moment equations

For the five-node boundary calculation we only need the degree-three case.
This module proves it directly from monic orthogonality and the inverse-Gram
reproducing equations.  The proof is normalization independent and therefore
applies both to the core measure and to its unnormalized squared-cubic
partner.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Polynomial

variable {ι : Type*} [Fintype ι]

/-- Moment pairing of a polynomial with a monomial. -/
def finitePolynomialMoment
    (lam w : ι → ℝ) (p : ℝ[X]) (n : ℕ) : ℝ :=
  ∑ i, w i * p.eval (lam i) * lam i ^ n

@[simp]
theorem finitePolynomialMoment_zero
    (lam w : ι → ℝ) (n : ℕ) :
    finitePolynomialMoment lam w 0 n = 0 := by
  simp [finitePolynomialMoment]

@[simp]
theorem finitePolynomialMoment_add
    (lam w : ι → ℝ) (p q : ℝ[X]) (n : ℕ) :
    finitePolynomialMoment lam w (p + q) n =
      finitePolynomialMoment lam w p n +
        finitePolynomialMoment lam w q n := by
  simp only [finitePolynomialMoment, eval_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp]
theorem finitePolynomialMoment_sub
    (lam w : ι → ℝ) (p q : ℝ[X]) (n : ℕ) :
    finitePolynomialMoment lam w (p - q) n =
      finitePolynomialMoment lam w p n -
        finitePolynomialMoment lam w q n := by
  simp only [finitePolynomialMoment, eval_sub]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp]
theorem finitePolynomialMoment_C_mul
    (lam w : ι → ℝ) (scalar : ℝ) (p : ℝ[X]) (n : ℕ) :
    finitePolynomialMoment lam w (C scalar * p) n =
      scalar * finitePolynomialMoment lam w p n := by
  simp only [finitePolynomialMoment, eval_mul, eval_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp]
theorem finitePolynomialMoment_mul_C
    (lam w : ι → ℝ) (p : ℝ[X]) (scalar : ℝ) (n : ℕ) :
    finitePolynomialMoment lam w (p * C scalar) n =
      scalar * finitePolynomialMoment lam w p n := by
  rw [mul_comm]
  exact finitePolynomialMoment_C_mul lam w scalar p n

@[simp]
theorem finitePolynomialMoment_X_sub_C_mul
    (lam w : ι → ℝ) (h : ℝ) (p : ℝ[X]) (n : ℕ) :
    finitePolynomialMoment lam w ((X - C h) * p) n =
      finitePolynomialMoment lam w p (n + 1) -
        h * finitePolynomialMoment lam w p n := by
  simp only [finitePolynomialMoment, eval_mul, eval_sub, eval_X, eval_C]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- Explicit coefficient form of a degree-at-most-two polynomial. -/
theorem polynomial_eq_coeff_two_one_zero_of_natDegree_le_two
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    p = C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  apply Polynomial.ext
  intro n
  by_cases h0 : n = 0
  · subst n
    simp
  by_cases h1 : n = 1
  · subst n
    simp
  by_cases h2 : n = 2
  · subst n
    simp
  have hn : 2 < n := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hn)]
  have h0' : (0 : ℕ) ≠ n := by omega
  have h1' : (1 : ℕ) ≠ n := by omega
  have h2' : (2 : ℕ) ≠ n := by omega
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
    h0, h1, h2, h0', h1', h2']

theorem polynomial_eval_eq_coeff_two_one_zero_of_natDegree_le_two
    {p : ℝ[X]} (hp : p.natDegree ≤ 2) (t : ℝ) :
    p.eval t = p.coeff 2 * t ^ 2 + p.coeff 1 * t + p.coeff 0 := by
  rw [polynomial_eq_coeff_two_one_zero_of_natDegree_le_two hp]
  simp

/-- Three nonsingular moment equations determine a quadratic-bounded
polynomial. -/
theorem polynomial_eq_zero_of_natDegree_le_two_of_moments
    {lam w : ι → ℝ} {p : ℝ[X]}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hp : p.natDegree ≤ 2)
    (hmoment : ∀ j : Fin 3,
      finitePolynomialMoment lam w p (j : ℕ) = 0) :
    p = 0 := by
  let a : Fin 3 → ℝ := fun j ↦ p.coeff (j : ℕ)
  have heval (t : ℝ) : lowerPolynomialEval a t = p.eval t := by
    rw [polynomial_eval_eq_coeff_two_one_zero_of_natDegree_le_two hp]
    simp [a, lowerPolynomialEval, Fin.sum_univ_three]
    ring
  have hmul : (finiteMomentGram 3 lam w).mulVec a = 0 := by
    funext j
    rw [finiteMomentGram_mulVec]
    simp only [Pi.zero_apply]
    simpa only [heval, finitePolynomialMoment] using hmoment j
  have ha : a = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  have h0 := congrFun ha (0 : Fin 3)
  have h1 := congrFun ha (1 : Fin 3)
  have h2 := congrFun ha (2 : Fin 3)
  simp [a] at h0 h1 h2
  rw [polynomial_eq_coeff_two_one_zero_of_natDegree_le_two hp]
  rw [h0, h1, h2]
  simp

/-- Explicit coefficient form of a monic cubic. -/
theorem polynomial_eq_coeff_three_two_one_zero_of_isMonicOfDegree_three
    {P : ℝ[X]} (hP : P.IsMonicOfDegree 3) :
    P = X ^ 3 + C (P.coeff 2) * X ^ 2 +
      C (P.coeff 1) * X + C (P.coeff 0) := by
  have hP3 : P.coeff 3 = 1 :=
    (Polynomial.isMonicOfDegree_iff P 3).mp hP |>.2
  apply Polynomial.ext
  intro n
  by_cases h0 : n = 0
  · subst n
    simp
  by_cases h1 : n = 1
  · subst n
    simp
  by_cases h2 : n = 2
  · subst n
    simp
  by_cases h3 : n = 3
  · subst n
    simp [hP3]
  have hn : 3 < n := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    (hP.natDegree_eq.trans_lt hn)]
  have h1' : (1 : ℕ) ≠ n := by omega
  have h2' : (2 : ℕ) ≠ n := by omega
  have h3' : (3 : ℕ) ≠ n := by omega
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
    h0, h1, h2, h3, h1', h2', h3']

theorem polynomial_eval_eq_coeff_three_two_one_zero_of_isMonicOfDegree_three
    {P : ℝ[X]} (hP : P.IsMonicOfDegree 3) (t : ℝ) :
    P.eval t = t ^ 3 + P.coeff 2 * t ^ 2 +
      P.coeff 1 * t + P.coeff 0 := by
  rw [polynomial_eq_coeff_three_two_one_zero_of_isMonicOfDegree_three hP]
  simp

theorem polynomial_eval_eq_sq_add_of_isMonicOfDegree_two
    {R : ℝ[X]} (hR : R.IsMonicOfDegree 2) (t : ℝ) :
    R.eval t = t ^ 2 + R.coeff 1 * t + R.coeff 0 := by
  have hR2 : R.coeff 2 = 1 :=
    (Polynomial.isMonicOfDegree_iff R 2).mp hR |>.2
  rw [polynomial_eval_eq_coeff_two_one_zero_of_natDegree_le_two
    hR.natDegree_eq.le, hR2]
  ring

/-- A monic quadratic orthogonal to constants and the linear monomial pairs
with the quadratic monomial by its squared norm. -/
theorem finitePolynomialMoment_monicQuadratic_two_eq_energy
    {lam w : ι → ℝ} {R : ℝ[X]}
    (hR : R.IsMonicOfDegree 2)
    (hR0 : finitePolynomialMoment lam w R 0 = 0)
    (hR1 : finitePolynomialMoment lam w R 1 = 0) :
    finitePolynomialMoment lam w R 2 =
      ∑ i, w i * R.eval (lam i) ^ 2 := by
  let r1 := R.coeff 1
  let r0 := R.coeff 0
  have hReval (t : ℝ) : R.eval t = t ^ 2 + r1 * t + r0 := by
    simpa [r1, r0] using
      polynomial_eval_eq_sq_add_of_isMonicOfDegree_two hR t
  calc
    finitePolynomialMoment lam w R 2 =
        ∑ i, w i * R.eval (lam i) *
          (R.eval (lam i) - r1 * lam i - r0) := by
      unfold finitePolynomialMoment
      apply Finset.sum_congr rfl
      intro i _
      rw [hReval]
      ring
    _ = (∑ i, w i * R.eval (lam i) ^ 2) -
          r1 * finitePolynomialMoment lam w R 1 -
            r0 * finitePolynomialMoment lam w R 0 := by
      unfold finitePolynomialMoment
      rw [Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, w i * R.eval (lam i) ^ 2 := by
      rw [hR0, hR1]
      ring

/-- Degree-three finite Christoffel--Darboux identity, stated in the exact
cross-multiplied form used at the five-node boundary. -/
theorem finite_threeStep_christoffelDarboux
    {lam w : ι → ℝ} {P R k : ℝ[X]} {H h : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hP : P.IsMonicOfDegree 3)
    (hR : R.IsMonicOfDegree 2)
    (hk : k.natDegree ≤ 2)
    (hPorth : ∀ j : Fin 3,
      finitePolynomialMoment lam w P (j : ℕ) = 0)
    (hRorth : ∀ j : Fin 2,
      finitePolynomialMoment lam w R (j : ℕ) = 0)
    (hkmoment : ∀ j : Fin 3,
      finitePolynomialMoment lam w k (j : ℕ) = h ^ (j : ℕ))
    (hH : H = ∑ i, w i * R.eval (lam i) ^ 2) :
    C H * (X - C h) * k =
      P * C (R.eval h) - R * C (P.eval h) := by
  have hP0 : finitePolynomialMoment lam w P 0 = 0 := hPorth 0
  have hP1 : finitePolynomialMoment lam w P 1 = 0 := hPorth 1
  have hP2 : finitePolynomialMoment lam w P 2 = 0 := hPorth 2
  have hR0 : finitePolynomialMoment lam w R 0 = 0 := hRorth 0
  have hR1 : finitePolynomialMoment lam w R 1 = 0 := hRorth 1
  have hk0 : finitePolynomialMoment lam w k 0 = 1 := by
    simpa using hkmoment 0
  have hk1 : finitePolynomialMoment lam w k 1 = h := by
    simpa using hkmoment 1
  have hk2 : finitePolynomialMoment lam w k 2 = h ^ 2 := by
    simpa using hkmoment 2
  have hRt2 : finitePolynomialMoment lam w R 2 = H := by
    rw [finitePolynomialMoment_monicQuadratic_two_eq_energy hR hR0 hR1,
      ← hH]
  have hReval (t : ℝ) :
      R.eval t = t ^ 2 + R.coeff 1 * t + R.coeff 0 :=
    polynomial_eval_eq_sq_add_of_isMonicOfDegree_two hR t
  have hPeval (t : ℝ) :
      P.eval t = t ^ 3 + P.coeff 2 * t ^ 2 +
        P.coeff 1 * t + P.coeff 0 :=
    polynomial_eval_eq_coeff_three_two_one_zero_of_isMonicOfDegree_three hP t
  have hpairkR_eval :
      (∑ i, w i * k.eval (lam i) * R.eval (lam i)) = R.eval h := by
    calc
      (∑ i, w i * k.eval (lam i) * R.eval (lam i)) =
          finitePolynomialMoment lam w k 2 +
            R.coeff 1 * finitePolynomialMoment lam w k 1 +
              R.coeff 0 * finitePolynomialMoment lam w k 0 := by
        unfold finitePolynomialMoment
        rw [Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hReval]
        ring
      _ = h ^ 2 + R.coeff 1 * h + R.coeff 0 := by
        rw [hk0, hk1, hk2]
        ring
      _ = R.eval h := by rw [hReval]
  have hpairkR_coeff :
      (∑ i, w i * k.eval (lam i) * R.eval (lam i)) =
        k.coeff 2 * H := by
    have hkeval (t : ℝ) :
        k.eval t = k.coeff 2 * t ^ 2 + k.coeff 1 * t + k.coeff 0 :=
      polynomial_eval_eq_coeff_two_one_zero_of_natDegree_le_two hk t
    calc
      (∑ i, w i * k.eval (lam i) * R.eval (lam i)) =
          k.coeff 2 * finitePolynomialMoment lam w R 2 +
            k.coeff 1 * finitePolynomialMoment lam w R 1 +
              k.coeff 0 * finitePolynomialMoment lam w R 0 := by
        unfold finitePolynomialMoment
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hkeval]
        ring
      _ = k.coeff 2 * H := by rw [hR0, hR1, hRt2]; ring
  have hlead : H * k.coeff 2 = R.eval h := by
    rw [mul_comm]
    exact hpairkR_coeff.symm.trans hpairkR_eval
  have hpairPk :
      (∑ i, w i * P.eval (lam i) * k.eval (lam i)) = 0 := by
    have hkeval (t : ℝ) :
        k.eval t = k.coeff 2 * t ^ 2 + k.coeff 1 * t + k.coeff 0 :=
      polynomial_eval_eq_coeff_two_one_zero_of_natDegree_le_two hk t
    calc
      (∑ i, w i * P.eval (lam i) * k.eval (lam i)) =
          k.coeff 2 * finitePolynomialMoment lam w P 2 +
            k.coeff 1 * finitePolynomialMoment lam w P 1 +
              k.coeff 0 * finitePolynomialMoment lam w P 0 := by
        unfold finitePolynomialMoment
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hkeval]
        ring
      _ = 0 := by rw [hP0, hP1, hP2]; ring
  have hk3 :
      finitePolynomialMoment lam w k 3 = h ^ 3 - P.eval h := by
    have hrelation :
        finitePolynomialMoment lam w k 3 +
            P.coeff 2 * finitePolynomialMoment lam w k 2 +
              P.coeff 1 * finitePolynomialMoment lam w k 1 +
                P.coeff 0 * finitePolynomialMoment lam w k 0 = 0 := by
      calc
        finitePolynomialMoment lam w k 3 +
              P.coeff 2 * finitePolynomialMoment lam w k 2 +
                P.coeff 1 * finitePolynomialMoment lam w k 1 +
                  P.coeff 0 * finitePolynomialMoment lam w k 0 =
            ∑ i, w i * P.eval (lam i) * k.eval (lam i) := by
          unfold finitePolynomialMoment
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [hPeval]
          ring
        _ = 0 := hpairPk
    rw [hk0, hk1, hk2] at hrelation
    rw [hPeval]
    linarith
  let F := C H * (X - C h) * k -
    (P * C (R.eval h) - R * C (P.eval h))
  have hP3 : P.coeff 3 = 1 :=
    (Polynomial.isMonicOfDegree_iff P 3).mp hP |>.2
  have hR3 : R.coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (hR.natDegree_eq.trans_lt (by omega))
  have hk3coeff : k.coeff 3 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hk.trans_lt (by omega))
  have hF3 : F.coeff 3 = 0 := by
    dsimp [F]
    norm_num [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Polynomial.coeff_X,
      hP3, hR3, hk3coeff]
    linarith
  have hFdeg3 : F.natDegree ≤ 3 := by
    have hleft : (C H * (X - C h) * k).natDegree ≤ 3 := by
      have hCdeg : (C H).natDegree ≤ 0 := by simp
      have hXdeg : (X - C h).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_X_sub_C]
      calc
        (C H * (X - C h) * k).natDegree ≤
            (C H).natDegree + (X - C h).natDegree + k.natDegree := by
          exact Polynomial.natDegree_mul_le.trans
            (Nat.add_le_add Polynomial.natDegree_mul_le le_rfl)
        _ ≤ 0 + 1 + 2 := by
          exact Nat.add_le_add (Nat.add_le_add hCdeg hXdeg) hk
        _ = 3 := by omega
    have hright :
        (P * C (R.eval h) - R * C (P.eval h)).natDegree ≤ 3 := by
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le
      · calc
          (P * C (R.eval h)).natDegree ≤
              P.natDegree + (C (R.eval h)).natDegree :=
            Polynomial.natDegree_mul_le
          _ = 3 := by rw [hP.natDegree_eq, Polynomial.natDegree_C]
      · calc
          (R * C (P.eval h)).natDegree ≤
              R.natDegree + (C (P.eval h)).natDegree :=
            Polynomial.natDegree_mul_le
          _ = 2 := by rw [hR.natDegree_eq, Polynomial.natDegree_C]
          _ ≤ 3 := by omega
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hleft hright)
  have hFdeg : F.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    by_cases hn3 : n = 3
    · simpa [hn3] using hF3
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (hFdeg3.trans_lt (by omega))
  have hFmoment (n : ℕ) :
      finitePolynomialMoment lam w F n =
        H * (finitePolynomialMoment lam w k (n + 1) -
          h * finitePolynomialMoment lam w k n) -
        (R.eval h * finitePolynomialMoment lam w P n -
          P.eval h * finitePolynomialMoment lam w R n) := by
    have hFpoly : F = C H * ((X - C h) * k) -
        (P * C (R.eval h) - R * C (P.eval h)) := by
      dsimp [F]
      ring
    rw [hFpoly]
    simp
  have hForth : ∀ j : Fin 3,
      finitePolynomialMoment lam w F (j : ℕ) = 0 := by
    intro j
    fin_cases j
    · rw [hFmoment 0, hk0, hk1, hP0, hR0]
      ring
    · rw [hFmoment 1, hk1, hk2, hP1, hR1]
      ring
    · rw [hFmoment 2, hk2, hk3, hP2, hRt2]
      ring
  have hFzero := polynomial_eq_zero_of_natDegree_le_two_of_moments
    hdet hFdeg hForth
  change F = 0 at hFzero
  exact sub_eq_zero.mp hFzero

end

end ProofProject
