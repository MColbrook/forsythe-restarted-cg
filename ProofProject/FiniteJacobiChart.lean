module

public import ProofProject.FiniteChristoffelDarboux
public import ProofProject.TwoStepResonance

@[expose] public section


/-!
# The preceding monic quadratic and its finite CD identity

This module exposes the degree-two canonical monic polynomial for a finite
measure.  It then specializes the moment-form Christoffel--Darboux theorem
to the canonical degree-three and degree-two polynomials used by restart
three.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical monic quadratic for a finite spectral weight. -/
def twoStepWeightPolynomial (lam w : ι → ℝ) : ℝ[X] :=
  twoStepLimitPolynomial
    (generalMonicCoefficients 2 lam w 1)
    (generalMonicCoefficients 2 lam w 0)

@[simp]
theorem twoStepWeightPolynomial_eval (lam w : ι → ℝ) (t : ℝ) :
    (twoStepWeightPolynomial lam w).eval t =
      generalMonicEval 2 (generalMonicCoefficients 2 lam w) t := by
  simp [twoStepWeightPolynomial, twoStepLimitPolynomial_eval,
    twoStepLimitEval, generalMonicEval, lowerPolynomialEval,
    Fin.sum_univ_two]
  ring

theorem twoStepWeightPolynomial_isMonicOfDegree (lam w : ι → ℝ) :
    (twoStepWeightPolynomial lam w).IsMonicOfDegree 2 :=
  twoStepLimitPolynomial_isMonicOfDegree _ _

/-- Canonical squared norm of the preceding monic quadratic. -/
def twoStepWeightPolynomialEnergy (lam w : ι → ℝ) : ℝ :=
  ∑ i, w i * (twoStepWeightPolynomial lam w).eval (lam i) ^ 2

theorem twoStepWeightPolynomial_orthogonal
    (lam w : ι → ℝ)
    (hdet : (finiteMomentGram 2 lam w).det ≠ 0)
    (j : Fin 2) :
    finitePolynomialMoment lam w (twoStepWeightPolynomial lam w) (j : ℕ) = 0 := by
  simpa [finitePolynomialMoment, twoStepWeightPolynomial_eval] using
    generalMonicCoefficients_orthogonal 2 lam w hdet j

/-- Recognition of the canonical monic quadratic from its two moment
equations. -/
theorem eq_twoStepWeightPolynomial_of_monic_orthogonal
    {lam w : ι → ℝ} {R : ℝ[X]}
    (hdet : (finiteMomentGram 2 lam w).det ≠ 0)
    (hR : R.IsMonicOfDegree 2)
    (horth : ∀ j : Fin 2,
      finitePolynomialMoment lam w R (j : ℕ) = 0) :
    R = twoStepWeightPolynomial lam w := by
  let d : Fin 2 → ℝ := fun j ↦ R.coeff (j : ℕ)
  have hReval (t : ℝ) :
      generalMonicEval 2 d t = R.eval t := by
    rw [polynomial_eval_eq_sq_add_of_isMonicOfDegree_two hR]
    simp [d, generalMonicEval, lowerPolynomialEval, Fin.sum_univ_two]
    ring
  have hdorth : ∀ j : Fin 2,
      ∑ i, w i * generalMonicEval 2 d (lam i) * lam i ^ (j : ℕ) = 0 := by
    intro j
    simpa [finitePolynomialMoment, hReval] using horth j
  have hd : d = generalMonicCoefficients 2 lam w :=
    generalMonicCoefficients_eq_of_orthogonal hdet hdorth
  have hR2 : R.coeff 2 = 1 :=
    (Polynomial.isMonicOfDegree_iff R 2).mp hR |>.2
  have hd1 : R.coeff 1 = generalMonicCoefficients 2 lam w 1 :=
    congrFun hd 1
  have hd0 : R.coeff 0 = generalMonicCoefficients 2 lam w 0 :=
    congrFun hd 0
  have hRform := polynomial_eq_coeff_two_one_zero_of_natDegree_le_two
    hR.natDegree_eq.le
  rw [hRform, hR2, hd1, hd0]
  simp [twoStepWeightPolynomial, twoStepLimitPolynomial]

/-- Recognition of the canonical monic cubic from its three moment
equations. -/
theorem eq_threeStepWeightPolynomial_of_monic_orthogonal
    {lam w : ι → ℝ} {P : ℝ[X]}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hP : P.IsMonicOfDegree 3)
    (horth : ∀ j : Fin 3,
      finitePolynomialMoment lam w P (j : ℕ) = 0) :
    P = threeStepWeightPolynomial lam w := by
  let d : Fin 3 → ℝ := fun j ↦ P.coeff (j : ℕ)
  have hPeval (t : ℝ) :
      generalMonicEval 3 d t = P.eval t := by
    rw [polynomial_eval_eq_coeff_three_two_one_zero_of_isMonicOfDegree_three hP]
    simp [d, generalMonicEval, lowerPolynomialEval, Fin.sum_univ_three]
    ring
  have hdorth : ∀ j : Fin 3,
      ∑ i, w i * generalMonicEval 3 d (lam i) * lam i ^ (j : ℕ) = 0 := by
    intro j
    simpa [finitePolynomialMoment, hPeval] using horth j
  have hd : d = generalMonicCoefficients 3 lam w :=
    generalMonicCoefficients_eq_of_orthogonal hdet hdorth
  have hd2 : P.coeff 2 = generalMonicCoefficients 3 lam w 2 :=
    congrFun hd 2
  have hd1 : P.coeff 1 = generalMonicCoefficients 3 lam w 1 :=
    congrFun hd 1
  have hd0 : P.coeff 0 = generalMonicCoefficients 3 lam w 0 :=
    congrFun hd 0
  rw [polynomial_eq_coeff_three_two_one_zero_of_isMonicOfDegree_three hP]
  rw [hd2, hd1, hd0]
  simp [threeStepWeightPolynomial, threeStepLimitPolynomial]

/-- The inverse-Gram reproducing kernel satisfies the exact degree-three
Christoffel--Darboux identity with the canonical preceding quadratic. -/
theorem threeStepWeightPolynomial_christoffelDarboux
    (lam w : ι → ℝ) (h : ℝ)
    (hdet3 : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdet2 : (finiteMomentGram 2 lam w).det ≠ 0) :
    C (twoStepWeightPolynomialEnergy lam w) * (X - C h) *
        threeStepReproducingKernelPolynomial lam w h =
      threeStepWeightPolynomial lam w *
          C ((twoStepWeightPolynomial lam w).eval h) -
        twoStepWeightPolynomial lam w *
          C ((threeStepWeightPolynomial lam w).eval h) := by
  apply finite_threeStep_christoffelDarboux hdet3
    (threeStepWeightPolynomial_isMonicOfDegree lam w)
    (twoStepWeightPolynomial_isMonicOfDegree lam w)
    (threeStepReproducingKernelPolynomial_natDegree_le_two lam w h)
  · intro j
    simpa [finitePolynomialMoment, threeStepWeightPolynomial_eval,
      threeStepWeightEval] using
      generalMonicCoefficients_orthogonal 3 lam w hdet3 j
  · exact twoStepWeightPolynomial_orthogonal lam w hdet2
  · exact threeStepReproducingKernelPolynomial_moment lam w h hdet3
  · rfl

end

end ProofProject
