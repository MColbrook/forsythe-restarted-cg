module

public import ProofProject.GeneralMomentGramInverse

@[expose] public section


/-!
# Canonical finite monic orthogonal polynomials

The lower coefficients of the monic degree-`r` polynomial are obtained from
one finite moment-Gram solve.  This gives a degree-independent canonical
coefficient interface for restart lengths two and three.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The moment vector paired with the leading monomial `t^r`. -/
def generalMonicMomentTail (r : ℕ) (lam w : ι → ℝ) : Fin r → ℝ :=
  fun j ↦ ∑ i, w i * lam i ^ (r + (j : ℕ))

/-- Lower coefficients of the canonical monic degree-`r` orthogonal
polynomial, written through the inverse moment Gram matrix. -/
def generalMonicCoefficients (r : ℕ) (lam w : ι → ℝ) : Fin r → ℝ :=
  -((finiteMomentGram r lam w)⁻¹).mulVec (generalMonicMomentTail r lam w)

/-- Weighted squared norm of a displayed monic degree-`r` polynomial. -/
def generalMonicEnergy (r : ℕ) (lam w : ι → ℝ) (a : Fin r → ℝ) : ℝ :=
  ∑ i, w i * generalMonicEval r a (lam i) ^ 2

theorem finiteMomentGram_mulVec_generalMonicCoefficients
    (r : ℕ) (lam w : ι → ℝ)
    (hdet : (finiteMomentGram r lam w).det ≠ 0) :
    (finiteMomentGram r lam w).mulVec
        (generalMonicCoefficients r lam w) =
      -generalMonicMomentTail r lam w := by
  let G := finiteMomentGram r lam w
  let b := generalMonicMomentTail r lam w
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
  have hright : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hunit
  change G.mulVec (-G⁻¹.mulVec b) = -b
  calc
    G.mulVec (-G⁻¹.mulVec b) = -(G.mulVec (G⁻¹.mulVec b)) := by
      exact Matrix.mulVec_neg (G⁻¹.mulVec b) G
    _ = -((G * G⁻¹).mulVec b) :=
      congrArg (fun v ↦ -v) (Matrix.mulVec_mulVec b G G⁻¹)
    _ = -b := by rw [hright, Matrix.one_mulVec]

/-- The canonical monic polynomial satisfies all `r` orthogonality
equations. -/
theorem generalMonicCoefficients_orthogonal
    (r : ℕ) (lam w : ι → ℝ)
    (hdet : (finiteMomentGram r lam w).det ≠ 0) (j : Fin r) :
    ∑ i, w i * generalMonicEval r (generalMonicCoefficients r lam w) (lam i) *
        lam i ^ (j : ℕ) = 0 := by
  let a := generalMonicCoefficients r lam w
  have hsolve := congrFun
    (finiteMomentGram_mulVec_generalMonicCoefficients r lam w hdet) j
  rw [finiteMomentGram_mulVec] at hsolve
  change
    (∑ i, w i * (lam i ^ r + lowerPolynomialEval a (lam i)) *
      lam i ^ (j : ℕ)) = 0
  calc
    (∑ i, w i * (lam i ^ r + lowerPolynomialEval a (lam i)) *
        lam i ^ (j : ℕ)) =
        generalMonicMomentTail r lam w j +
          ∑ i, w i * lowerPolynomialEval a (lam i) *
            lam i ^ (j : ℕ) := by
      unfold generalMonicMomentTail
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
      ring
    _ = 0 := by
      rw [hsolve]
      simp

/-- Nonsingularity makes the lower coefficient vector of a monic orthogonal
polynomial unique. -/
theorem generalMonicCoefficients_unique
    {r : ℕ} {lam w : ι → ℝ} {a b : Fin r → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (ha : ∀ j : Fin r,
      ∑ i, w i * generalMonicEval r a (lam i) * lam i ^ (j : ℕ) = 0)
    (hb : ∀ j : Fin r,
      ∑ i, w i * generalMonicEval r b (lam i) * lam i ^ (j : ℕ) = 0) :
    a = b := by
  have hzero : (finiteMomentGram r lam w).mulVec (a - b) = 0 := by
    rw [generalMonicCoeffDiff_moment_equations]
    funext j
    calc
      (∑ i, w i *
          (generalMonicEval r a (lam i) - generalMonicEval r b (lam i)) *
            lam i ^ (j : ℕ)) =
          (∑ i, w i * generalMonicEval r a (lam i) * lam i ^ (j : ℕ)) -
            ∑ i, w i * generalMonicEval r b (lam i) * lam i ^ (j : ℕ) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [ha j, hb j]; ring
  have hab : a - b = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hdet hzero
  exact sub_eq_zero.mp hab

theorem generalMonicCoefficients_eq_of_orthogonal
    {r : ℕ} {lam w : ι → ℝ} {a : Fin r → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (ha : ∀ j : Fin r,
      ∑ i, w i * generalMonicEval r a (lam i) * lam i ^ (j : ℕ) = 0) :
    a = generalMonicCoefficients r lam w := by
  apply generalMonicCoefficients_unique hdet ha
  exact generalMonicCoefficients_orthogonal r lam w hdet

/-- Monomial orthogonality is equivalent to orthogonality against every
displayed lower-degree coefficient vector. -/
theorem generalMonic_orthogonal_lowerPolynomial
    {r : ℕ} {lam w : ι → ℝ} {a : Fin r → ℝ}
    (ha : ∀ j : Fin r,
      ∑ i, w i * generalMonicEval r a (lam i) * lam i ^ (j : ℕ) = 0)
    (d : Fin r → ℝ) :
    ∑ i, w i * generalMonicEval r a (lam i) *
        lowerPolynomialEval d (lam i) = 0 := by
  unfold lowerPolynomialEval
  calc
    (∑ i, w i * generalMonicEval r a (lam i) *
        (∑ j, d j * lam i ^ (j : ℕ))) =
        ∑ i, ∑ j, w i * generalMonicEval r a (lam i) *
          (d j * lam i ^ (j : ℕ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ j, ∑ i, w i * generalMonicEval r a (lam i) *
          (d j * lam i ^ (j : ℕ)) := Finset.sum_comm
    _ = ∑ j, d j *
          (∑ i, w i * generalMonicEval r a (lam i) *
            lam i ^ (j : ℕ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [ha j, mul_zero]

/-- The canonical monic orthogonal polynomial minimizes weighted squared
norm among all monic polynomials of the same degree. -/
theorem generalMonicEnergy_minimal
    (r : ℕ) (lam w : ι → ℝ) (d : Fin r → ℝ)
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hw : ∀ i, 0 ≤ w i) :
    generalMonicEnergy r lam w (generalMonicCoefficients r lam w) ≤
      generalMonicEnergy r lam w d := by
  let a := generalMonicCoefficients r lam w
  have horth : ∑ i, w i * generalMonicEval r a (lam i) *
      lowerPolynomialEval (d - a) (lam i) = 0 := by
    apply generalMonic_orthogonal_lowerPolynomial
    intro j
    simpa [a] using generalMonicCoefficients_orthogonal r lam w hdet j
  have hexpand : generalMonicEnergy r lam w d =
      generalMonicEnergy r lam w a +
        ∑ i, w i * lowerPolynomialEval (d - a) (lam i) ^ 2 := by
    unfold generalMonicEnergy
    calc
      (∑ i, w i * generalMonicEval r d (lam i) ^ 2) =
          ∑ i, w i *
            (generalMonicEval r a (lam i) +
              lowerPolynomialEval (d - a) (lam i)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        have hd := generalMonicEval_sub d a (lam i)
        rw [show generalMonicEval r d (lam i) =
            generalMonicEval r a (lam i) +
              lowerPolynomialEval (d - a) (lam i) by linarith]
      _ = (∑ i, w i * generalMonicEval r a (lam i) ^ 2) +
          (∑ i, w i * lowerPolynomialEval (d - a) (lam i) ^ 2) +
          2 * (∑ i, w i * generalMonicEval r a (lam i) *
            lowerPolynomialEval (d - a) (lam i)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i, w i * generalMonicEval r a (lam i) ^ 2) +
          ∑ i, w i * lowerPolynomialEval (d - a) (lam i) ^ 2 := by
        rw [horth]
        ring
  rw [hexpand]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _))

end

end ProofProject
