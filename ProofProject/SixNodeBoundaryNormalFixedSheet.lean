module

public import ProofProject.SixNodeSignedEndpointReconstructedReturn

@[expose] public section


/-!
# Boundary-regular zero normal implies an exact six-node fixed sheet

This is the converse direction needed on the signed endpoint chart.  It is
purely algebraic and uses only the regular denominators and probability
normalization, not positivity.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- An affine polynomial with two distinct zeros is the zero polynomial. -/
theorem polynomial_eq_zero_of_natDegree_le_one_of_two_eval_eq_zero
    {U : Polynomial ℝ} {a b : ℝ}
    (hdeg : U.natDegree ≤ 1) (hab : a ≠ b)
    (ha : U.eval a = 0) (hb : U.eval b = 0) : U = 0 := by
  have ha' : U.coeff 1 * a + U.coeff 0 = 0 := by
    rw [← affinePolynomial_eval_eq_coefficients hdeg]
    exact ha
  have hb' : U.coeff 1 * b + U.coeff 0 = 0 := by
    rw [← affinePolynomial_eval_eq_coefficients hdeg]
    exact hb
  have hmul : (a - b) * U.coeff 1 = 0 := by
    calc
      (a - b) * U.coeff 1 =
          (U.coeff 1 * a + U.coeff 0) -
            (U.coeff 1 * b + U.coeff 0) := by ring
      _ = 0 := by rw [ha', hb']; ring
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hcoeffOne : U.coeff 1 = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hsub
  have hcoeffZero : U.coeff 0 = 0 := by
    simpa [hcoeffOne] using ha'
  apply Polynomial.ext
  intro n
  by_cases hn0 : n = 0
  · subst n
    simp [hcoeffZero]
  by_cases hn1 : n = 1
  · subst n
    simp [hcoeffOne]
  · have hn : 1 < n := by omega
    simpa using Polynomial.coeff_eq_zero_of_natDegree_lt
      (hdeg.trans_lt hn)

/-- On the boundary-regular probability chart, a zero explicit affine
factor normal forces the exact two-block fixed-sheet identity. -/
theorem sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hnormal : sixNodeExplicitFactorNormal lam w = 0) :
    sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam w) := by
  let H := threeStepWeightEnergy lam w
  let H₁ := threeStepWeightEnergy lam (threeStepWeightMap lam w)
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let K₁ := sixNodeExplicitRecoveredQuadratic lam
    (threeStepWeightMap lam w)
  let U := sixNodeExplicitFactorNormal lam w
  let D := sixNodeNodalPolynomial lam
  let P := sixNodeCanonicalCubic lam w
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
  have hK : Polynomial.IsMonicOfDegree K 2 := by
    simpa [K] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hdet henergy
  have hK₁ : Polynomial.IsMonicOfDegree K₁ 2 := by
    simpa [K₁] using
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hdetNext henergyNext
  have hfactor : K * P * Q =
      D * (K + U) + Polynomial.C H₁ * K₁ := by
    simpa [K, P, Q, D, U, H₁] using
      sixNode_explicit_factor_identity_of_regular
        hlam hdet henergy hdetNext henergyNext
  have hU : U = 0 := by simpa [U] using hnormal
  have hdivScaled : K ∣ Polynomial.C H₁ * K₁ := by
    refine ⟨P * Q - D, ?_⟩
    rw [hU, add_zero] at hfactor
    calc
      Polynomial.C H₁ * K₁ = K * P * Q - D * K := by
        rw [hfactor]
        ring
      _ = K * (P * Q - D) := by ring
  have hunit : IsUnit (Polynomial.C H₁) := by
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      simpa [H₁] using henergyNext))
  have hdiv : K ∣ K₁ := by
    exact hunit.dvd_mul_left.mp hdivScaled
  have hK₁eq : K₁ = K :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      hK.monic hK₁.monic hdiv (by rw [hK.natDegree_eq, hK₁.natDegree_eq])
  have hfixedH₁ : P * Q = D + Polynomial.C H₁ := by
    apply mul_left_cancel₀ hK.monic.ne_zero
    rw [mul_add]
    calc
      K * (P * Q) = K * P * Q := by ring
      _ = D * (K + U) + Polynomial.C H₁ * K₁ := hfactor
      _ = K * D + K * Polynomial.C H₁ := by rw [hU, hK₁eq]; ring
  have hKQmonic : Polynomial.IsMonicOfDegree (K * Q) 5 := by
    simpa [Q] using hK.mul
      (sixNodeCanonicalCubic_isMonicOfDegree lam
        (threeStepWeightMap lam w))
  have hKQdegree : (K * Q).degree < (6 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hKQmonic.monic.ne_zero,
      hKQmonic.natDegree_eq]
    norm_num
  have hKQcoeff : (K * Q).coeff 5 = 1 := by
    rw [← hKQmonic.natDegree_eq]
    exact hKQmonic.monic.coeff_natDegree
  have hKQsum :
      ∑ i : Fin 6, sixNodeNodalWeight lam i *
          K.eval (lam i) * Q.eval (lam i) = 1 := by
    have hlag := lagrange_six_coeff_five hlam hKQdegree
    calc
      ∑ i : Fin 6, sixNodeNodalWeight lam i *
          K.eval (lam i) * Q.eval (lam i) =
          ∑ i : Fin 6, (K * Q).eval (lam i) *
            sixNodeNodalWeight lam i := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [Polynomial.eval_mul]
              ring
      _ = (K * Q).coeff 5 := hlag
      _ = 1 := hKQcoeff
  have hsumProduct :
      ∑ i : Fin 6, w i * P.eval (lam i) * Q.eval (lam i) = H := by
    calc
      ∑ i : Fin 6, w i * P.eval (lam i) * Q.eval (lam i) =
          ∑ i : Fin 6, (H * sixNodeNodalWeight lam i *
            K.eval (lam i)) * Q.eval (lam i) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [sixNode_explicit_recovery_identity_of_regular
                hlam hdet henergy i]
      _ = H * (∑ i : Fin 6, sixNodeNodalWeight lam i *
          K.eval (lam i) * Q.eval (lam i)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = H := by rw [hKQsum, mul_one]
  have hsumProductH₁ :
      ∑ i : Fin 6, w i * P.eval (lam i) * Q.eval (lam i) = H₁ := by
    calc
      ∑ i : Fin 6, w i * P.eval (lam i) * Q.eval (lam i) =
          ∑ i : Fin 6, w i * H₁ := by
            apply Finset.sum_congr rfl
            intro i _
            have hi := congrArg (fun F : Polynomial ℝ ↦ F.eval (lam i))
              hfixedH₁
            simp only [Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_C] at hi
            rw [sixNodeNodalPolynomial_eval_node] at hi
            have hi' : P.eval (lam i) * Q.eval (lam i) = H₁ := by
              simpa using hi
            calc
              w i * P.eval (lam i) * Q.eval (lam i) =
                  w i * (P.eval (lam i) * Q.eval (lam i)) := by ring
              _ = w i * H₁ := by rw [hi']
      _ = H₁ * ∑ i : Fin 6, w i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = H₁ := by rw [hsum, mul_one]
  have hHeq : H₁ = H := hsumProductH₁.symm.trans hsumProduct
  rw [hHeq] at hfixedH₁
  simpa [P, Q, D, H] using hfixedH₁

end

end ProofProject
