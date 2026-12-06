module

public import ProofProject.RestartFourPhaseFactorFixedSheet

@[expose] public section


/-!
# Explicit scalar formulas for the restart-four phase quotient

Division of a monic degree-nine phase product by the fixed monic sextic is
triangular in its four highest coefficients.  Recording that triangular
formula makes the intrinsic coordinates finite-dimensional polynomial
functions; later analyticity arguments therefore never need a topology on
polynomial long division.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The monic cubic recovered from the four highest coefficients of `F/D`,
where `D` is monic of degree six and `F` is monic of degree nine. -/
def restartFourMonicSexticTopCubic
    (D F : ℝ[X]) : ℝ[X] :=
  let q₂ := F.coeff 8 - D.coeff 5
  let q₁ := F.coeff 7 - D.coeff 5 * q₂ - D.coeff 4
  let q₀ := F.coeff 6 - D.coeff 5 * q₁ - D.coeff 4 * q₂ - D.coeff 3
  X ^ 3 + C q₂ * X ^ 2 + C q₁ * X + C q₀

@[simp] theorem restartFourMonicSexticTopCubic_coeff_three
    (D F : ℝ[X]) :
    (restartFourMonicSexticTopCubic D F).coeff 3 = 1 := by
  simp [restartFourMonicSexticTopCubic, coeff_mul_X_pow']

@[simp] theorem restartFourMonicSexticTopCubic_coeff_two
    (D F : ℝ[X]) :
    (restartFourMonicSexticTopCubic D F).coeff 2 =
      F.coeff 8 - D.coeff 5 := by
  simp [restartFourMonicSexticTopCubic, coeff_mul_X_pow']

@[simp] theorem restartFourMonicSexticTopCubic_coeff_one
    (D F : ℝ[X]) :
    (restartFourMonicSexticTopCubic D F).coeff 1 =
      F.coeff 7 - D.coeff 5 * (F.coeff 8 - D.coeff 5) - D.coeff 4 := by
  simp [restartFourMonicSexticTopCubic, coeff_mul_X_pow']

@[simp] theorem restartFourMonicSexticTopCubic_coeff_zero
    (D F : ℝ[X]) :
    (restartFourMonicSexticTopCubic D F).coeff 0 =
      F.coeff 6 -
          D.coeff 5 *
            (F.coeff 7 - D.coeff 5 * (F.coeff 8 - D.coeff 5) - D.coeff 4) -
          D.coeff 4 * (F.coeff 8 - D.coeff 5) - D.coeff 3 := by
  simp [restartFourMonicSexticTopCubic, coeff_mul_X_pow']

theorem restartFourMonicSexticTopCubic_isMonicOfDegree
    (D F : ℝ[X]) :
    IsMonicOfDegree (restartFourMonicSexticTopCubic D F) 3 := by
  rw [restartFourMonicSexticTopCubic]
  rw [show
    X ^ 3 + C (F.coeff 8 - D.coeff 5) * X ^ 2 +
          C (F.coeff 7 - D.coeff 5 * (F.coeff 8 - D.coeff 5) - D.coeff 4) * X +
          C (F.coeff 6 -
            D.coeff 5 *
              (F.coeff 7 - D.coeff 5 * (F.coeff 8 - D.coeff 5) - D.coeff 4) -
            D.coeff 4 * (F.coeff 8 - D.coeff 5) - D.coeff 3) =
        X ^ 3 +
          (C (F.coeff 8 - D.coeff 5) * X ^ 2 +
            C (F.coeff 7 - D.coeff 5 * (F.coeff 8 - D.coeff 5) - D.coeff 4) * X +
            C (F.coeff 6 -
              D.coeff 5 *
                (F.coeff 7 - D.coeff 5 * (F.coeff 8 - D.coeff 5) - D.coeff 4) -
              D.coeff 4 * (F.coeff 8 - D.coeff 5) - D.coeff 3)) by ring]
  apply (isMonicOfDegree_X_pow ℝ 3).add_right
  calc
    (C (F.coeff 8 - D.coeff 5) * X ^ 2 +
        C (F.coeff 7 - D.coeff 5 * (F.coeff 8 - D.coeff 5) - D.coeff 4) * X +
        C (F.coeff 6 -
          D.coeff 5 *
            (F.coeff 7 - D.coeff 5 * (F.coeff 8 - D.coeff 5) - D.coeff 4) -
          D.coeff 4 * (F.coeff 8 - D.coeff 5) - D.coeff 3)).natDegree ≤ 2 := by
      apply (natDegree_add_le _ _).trans
      apply max_le
      · apply (natDegree_add_le _ _).trans
        apply max_le
        · exact (natDegree_C_mul_le _ _).trans
            (natDegree_X_pow_le (R := ℝ) 2)
        · exact (natDegree_C_mul_le _ _).trans
            (natDegree_X_le.trans (by omega))
      · exact (natDegree_C _).le.trans (by norm_num)
    _ < 3 := by omega

private theorem coeff_monicSix_mul_monicThree_nine
    {D Q : ℝ[X]} (hD : IsMonicOfDegree D 6)
    (hQ : IsMonicOfDegree Q 3) :
    (D * Q).coeff 9 = 1 := by
  have hD6 : D.coeff 6 = 1 :=
    (isMonicOfDegree_iff D 6).mp hD |>.2
  have hQ3 : Q.coeff 3 = 1 :=
    (isMonicOfDegree_iff Q 3).mp hQ |>.2
  have hDzero (n : ℕ) (hn : 6 < n) : D.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hD.natDegree_eq.trans_lt hn)
  have hQzero (n : ℕ) (hn : 3 < n) : Q.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hQ.natDegree_eq.trans_lt hn)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, hDzero, hQzero, hD6, hQ3]

private theorem coeff_monicSix_mul_monicThree_eight
    {D Q : ℝ[X]} (hD : IsMonicOfDegree D 6)
    (hQ : IsMonicOfDegree Q 3) :
    (D * Q).coeff 8 = D.coeff 5 + Q.coeff 2 := by
  have hD6 : D.coeff 6 = 1 :=
    (isMonicOfDegree_iff D 6).mp hD |>.2
  have hQ3 : Q.coeff 3 = 1 :=
    (isMonicOfDegree_iff Q 3).mp hQ |>.2
  have hDzero (n : ℕ) (hn : 6 < n) : D.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hD.natDegree_eq.trans_lt hn)
  have hQzero (n : ℕ) (hn : 3 < n) : Q.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hQ.natDegree_eq.trans_lt hn)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, hDzero, hQzero, hD6, hQ3]

private theorem coeff_monicSix_mul_monicThree_seven
    {D Q : ℝ[X]} (hD : IsMonicOfDegree D 6)
    (hQ : IsMonicOfDegree Q 3) :
    (D * Q).coeff 7 =
      D.coeff 4 + D.coeff 5 * Q.coeff 2 + Q.coeff 1 := by
  have hD6 : D.coeff 6 = 1 :=
    (isMonicOfDegree_iff D 6).mp hD |>.2
  have hQ3 : Q.coeff 3 = 1 :=
    (isMonicOfDegree_iff Q 3).mp hQ |>.2
  have hDzero (n : ℕ) (hn : 6 < n) : D.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hD.natDegree_eq.trans_lt hn)
  have hQzero (n : ℕ) (hn : 3 < n) : Q.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hQ.natDegree_eq.trans_lt hn)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, hDzero, hQzero, hD6, hQ3]

private theorem coeff_monicSix_mul_monicThree_six
    {D Q : ℝ[X]} (hD : IsMonicOfDegree D 6)
    (hQ : IsMonicOfDegree Q 3) :
    (D * Q).coeff 6 =
      D.coeff 3 + D.coeff 4 * Q.coeff 2 +
        D.coeff 5 * Q.coeff 1 + Q.coeff 0 := by
  have hD6 : D.coeff 6 = 1 :=
    (isMonicOfDegree_iff D 6).mp hD |>.2
  have hQ3 : Q.coeff 3 = 1 :=
    (isMonicOfDegree_iff Q 3).mp hQ |>.2
  have hQzero (n : ℕ) (hn : 3 < n) : Q.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hQ.natDegree_eq.trans_lt hn)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, hQzero, hD6, hQ3]

/-- The triangular top-coefficient formula recovers the exact quotient in
the presence of any remainder of degree at most five. -/
theorem restartFourMonicSexticTopCubic_eq_of_factor
    {D F Q R : ℝ[X]}
    (hD : IsMonicOfDegree D 6)
    (hQ : IsMonicOfDegree Q 3)
    (hR : R.natDegree ≤ 5)
    (hfactor : F = D * Q + R) :
    restartFourMonicSexticTopCubic D F = Q := by
  have hR6 : R.coeff 6 = 0 :=
    coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  have hR7 : R.coeff 7 = 0 :=
    coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  have hR8 : R.coeff 8 = 0 :=
    coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by omega))
  have hF8 : F.coeff 8 = D.coeff 5 + Q.coeff 2 := by
    rw [hfactor, coeff_add, hR8, add_zero,
      coeff_monicSix_mul_monicThree_eight hD hQ]
  have hF7 : F.coeff 7 =
      D.coeff 4 + D.coeff 5 * Q.coeff 2 + Q.coeff 1 := by
    rw [hfactor, coeff_add, hR7, add_zero,
      coeff_monicSix_mul_monicThree_seven hD hQ]
  have hF6 : F.coeff 6 =
      D.coeff 3 + D.coeff 4 * Q.coeff 2 +
        D.coeff 5 * Q.coeff 1 + Q.coeff 0 := by
    rw [hfactor, coeff_add, hR6, add_zero,
      coeff_monicSix_mul_monicThree_six hD hQ]
  apply Polynomial.ext
  intro n
  by_cases h0 : n = 0
  · subst n
    simp [hF6, hF7, hF8]
    ring
  by_cases h1 : n = 1
  · subst n
    simp [hF7, hF8]
    ring
  by_cases h2 : n = 2
  · subst n
    simp [hF8]
  by_cases h3 : n = 3
  · subst n
    simp
    exact (isMonicOfDegree_iff Q 3).mp hQ |>.2.symm
  · have hn : 3 < n := by omega
    rw [coeff_eq_zero_of_natDegree_lt
        ((restartFourMonicSexticTopCubic_isMonicOfDegree D F).natDegree_eq.trans_lt hn),
      coeff_eq_zero_of_natDegree_lt (hQ.natDegree_eq.trans_lt hn)]

/-- The explicit quotient attached to a phase-polynomial pair. -/
def restartFourPhaseExplicitQuotient
    (d : RestartFourAlgebraicData) (q a : ℝ) (A B : ℝ[X]) : ℝ[X] :=
  restartFourMonicSexticTopCubic (restartFourDelta d q)
    (restartFourPhaseFactorProduct a A B)

/-- For monic quartic phases satisfying the four factor moments, the
explicit triangular cubic is the Mathlib monic quotient. -/
theorem restartFourPhaseExplicitQuotient_eq_factorQuotient
    {d : RestartFourAlgebraicData} {q a : ℝ} {A B : ℝ[X]}
    (hA : IsMonicOfDegree A 4) (hB : IsMonicOfDegree B 4)
    (hremainder :
      (restartFourPhaseFactorRemainder d q a A B).natDegree ≤ 1) :
    restartFourPhaseExplicitQuotient d q a A B =
      restartFourPhaseFactorQuotient d q a A B := by
  let D := restartFourDelta d q
  let F := restartFourPhaseFactorProduct a A B
  let Q := restartFourPhaseFactorQuotient d q a A B
  let R := restartFourPhaseFactorRemainder d q a A B
  have hD := restartFourDelta_isMonicOfDegree d q
  have hF : IsMonicOfDegree F 9 := by
    dsimp only [F, restartFourPhaseFactorProduct]
    exact ((isMonicOfDegree_X_sub_one a).mul hA).mul hB
  have hQdegree : Q.natDegree = 3 := by
    dsimp only [Q, restartFourPhaseFactorQuotient]
    rw [natDegree_divByMonic _ hD.monic,
      hF.natDegree_eq, hD.natDegree_eq]
  have hDFdegree : D.degree ≤ F.degree := by
    rw [degree_eq_natDegree hD.monic.ne_zero,
      degree_eq_natDegree hF.monic.ne_zero,
      hD.natDegree_eq, hF.natDegree_eq]
    norm_num
  have hQmonic : Q.Monic := by
    rw [Monic.def]
    dsimp only [Q, restartFourPhaseFactorQuotient]
    rw [leadingCoeff_divByMonic_of_monic hD.monic hDFdegree,
      hF.leadingCoeff_eq]
  have hQ : IsMonicOfDegree Q 3 := ⟨hQdegree, hQmonic⟩
  have hfactor : F = D * Q + R := by
    dsimp only [F, D, Q, R]
    rw [restartFourPhaseFactor_decomposition]
    ring
  exact restartFourMonicSexticTopCubic_eq_of_factor hD hQ
    (hremainder.trans (by omega)) hfactor

end

end ProofProject
