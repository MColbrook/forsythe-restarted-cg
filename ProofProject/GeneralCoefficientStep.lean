module

public import ProofProject.GeneralDoubleOrthogonality

@[expose] public section


/-!
# Degree-independent coefficient increments

This module contains the finite moment solve used after double orthogonality.
The degree is arbitrary: a monic degree-`r` nodal polynomial is represented by
its `r` lower coefficients, and the corresponding moment Gram matrix recovers
those coefficients from its moments.  An explicit left inverse gives a
quantitative coefficient bound without choosing a determinant formula.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Evaluation of the lower-degree part `∑ j, c_j t^j`. -/
def lowerPolynomialEval {r : ℕ} (c : Fin r → ℝ) (t : ℝ) : ℝ :=
  ∑ j, c j * t ^ (j : ℕ)

/-- Evaluation of the monic degree-`r` polynomial with lower coefficients `c`. -/
def generalMonicEval (r : ℕ) (c : Fin r → ℝ) (t : ℝ) : ℝ :=
  t ^ r + lowerPolynomialEval c t

/-- The degree-`r` moment Gram matrix in the monomial basis `1,t...,t^(r-1)`. -/
def finiteMomentGram (r : ℕ) (lam w : ι → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun j k ↦ ∑ i, w i * lam i ^ ((j : ℕ) + (k : ℕ))

/-- A convenient entrywise `ℓ¹` envelope for a finite matrix. -/
def matrixAbsSum {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, |A i j|

theorem matrixAbsSum_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : 0 ≤ matrixAbsSum A := by
  unfold matrixAbsSum
  positivity

theorem generalMonicEval_sub {r : ℕ} (c d : Fin r → ℝ) (t : ℝ) :
    generalMonicEval r c t - generalMonicEval r d t =
      lowerPolynomialEval (c - d) t := by
  simp only [generalMonicEval, lowerPolynomialEval, Pi.sub_apply]
  calc
    t ^ r + (∑ j, c j * t ^ (j : ℕ)) -
        (t ^ r + ∑ j, d j * t ^ (j : ℕ)) =
        (∑ j, c j * t ^ (j : ℕ)) - ∑ j, d j * t ^ (j : ℕ) := by
      ring
    _ = ∑ j, (c j * t ^ (j : ℕ) - d j * t ^ (j : ℕ)) := by
      rw [Finset.sum_sub_distrib]
    _ = ∑ j, (c j - d j) * t ^ (j : ℕ) := by
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Moments of a lower-degree polynomial are multiplication by the moment Gram
matrix. -/
theorem finiteMomentGram_mulVec (r : ℕ) (lam w : ι → ℝ)
    (c : Fin r → ℝ) (j : Fin r) :
    (finiteMomentGram r lam w).mulVec c j =
      ∑ i, w i * lowerPolynomialEval c (lam i) * lam i ^ (j : ℕ) := by
  classical
  change
    (∑ k : Fin r, (∑ i : ι,
      w i * lam i ^ ((j : ℕ) + (k : ℕ))) * c k) =
      ∑ i : ι, w i * (∑ k : Fin r, c k * lam i ^ (k : ℕ)) *
        lam i ^ (j : ℕ)
  calc
    (∑ k : Fin r, (∑ i : ι,
        w i * lam i ^ ((j : ℕ) + (k : ℕ))) * c k) =
        ∑ k : Fin r, ∑ i : ι,
          w i * lam i ^ ((j : ℕ) + (k : ℕ)) * c k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
    _ = ∑ i : ι, ∑ k : Fin r,
        w i * lam i ^ ((j : ℕ) + (k : ℕ)) * c k := Finset.sum_comm
    _ = ∑ i : ι, w i * (∑ k : Fin r, c k * lam i ^ (k : ℕ)) *
        lam i ^ (j : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add]
      ring

/-- The moment equations for the difference of two monic degree-`r` nodal
polynomials. -/
theorem generalMonicCoeffDiff_moment_equations
    (r : ℕ) (lam w : ι → ℝ) (c d : Fin r → ℝ) :
    (finiteMomentGram r lam w).mulVec (c - d) =
      fun j : Fin r ↦ ∑ i, w i *
        (generalMonicEval r c (lam i) - generalMonicEval r d (lam i)) *
          lam i ^ (j : ℕ) := by
  funext j
  rw [finiteMomentGram_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [generalMonicEval_sub]

/-- A quantitative finite-dimensional solve from any displayed left inverse.
The entrywise matrix envelope is intentionally elementary and is easy to bound
uniformly on a compact regular set. -/
theorem coefficient_abs_le_of_leftInverse
    {r : ℕ} {G R : Matrix (Fin r) (Fin r) ℝ}
    {d e : Fin r → ℝ} {E : ℝ}
    (hleft : R * G = 1) (heq : G.mulVec d = e)
    (hE : 0 ≤ E) (he : ∀ j, |e j| ≤ E) (j : Fin r) :
    |d j| ≤ matrixAbsSum R * E := by
  have hd : d = R.mulVec e := by
    calc
      d = (1 : Matrix (Fin r) (Fin r) ℝ).mulVec d := by
        rw [Matrix.one_mulVec]
      _ = (R * G).mulVec d := by rw [hleft]
      _ = R.mulVec (G.mulVec d) := (Matrix.mulVec_mulVec d R G).symm
      _ = R.mulVec e := by rw [heq]
  rw [hd]
  unfold Matrix.mulVec dotProduct
  calc
    |∑ k, R j k * e k| ≤ ∑ k, |R j k * e k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |R j k| * |e k| := by
      apply Finset.sum_congr rfl
      intro k _
      rw [abs_mul]
    _ ≤ ∑ k, |R j k| * E := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (he k) (abs_nonneg _)
    _ = (∑ k, |R j k|) * E := by rw [Finset.sum_mul]
    _ ≤ matrixAbsSum R * E := by
      gcongr
      unfold matrixAbsSum
      exact Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg (R i k))
        (Finset.mem_univ j)

/-- Absolute-value estimate for the right side of general double
orthogonality, with the squared defect kept abstract. -/
theorem general_double_orthogonality_abs_le
    {w₀ w₁ w₂ p₀ p₁ p₂ phi : ι → ℝ} {H₀ H₁ B D : ℝ}
    (hupdate₀ : ∀ i, w₁ i = w₀ i * p₀ i ^ 2 / H₀)
    (hupdate₁ : ∀ i, w₂ i = w₁ i * p₁ i ^ 2 / H₁)
    (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (horth₀ : ∑ i, w₀ i * p₀ i * phi i = 0)
    (horth₁ : ∑ i, w₁ i * p₁ i * phi i = 0)
    (horth₂ : ∑ i, w₂ i * p₂ i * phi i = 0)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (hB : 0 ≤ B)
    (hphi : ∀ i, |p₀ i * phi i| ≤ B)
    (_hD : 0 ≤ D)
    (hdefect : ∑ i, w₀ i * (p₀ i * p₁ i - H₁) ^ 2 ≤ D) :
    |∑ i, w₂ i * (p₂ i - p₀ i) * phi i| ≤
      B * D / (H₀ * H₁) := by
  rw [general_double_orthogonality hupdate₀ hupdate₁ hH₀.ne' hH₁.ne'
    horth₀ horth₁ horth₂, abs_mul, abs_neg, abs_inv,
    abs_of_pos (mul_pos hH₀ hH₁)]
  have hsum :
      |∑ i, w₀ i * p₀ i * phi i * (p₀ i * p₁ i - H₁) ^ 2| ≤ B * D := by
    calc
      |∑ i, w₀ i * p₀ i * phi i * (p₀ i * p₁ i - H₁) ^ 2| ≤
          ∑ i, |w₀ i * p₀ i * phi i * (p₀ i * p₁ i - H₁) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, w₀ i * B * (p₀ i * p₁ i - H₁) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_mul, abs_mul, abs_sq, abs_of_nonneg (hw₀ i)]
        calc
          w₀ i * |p₀ i| * |phi i| * (p₀ i * p₁ i - H₁) ^ 2 =
          w₀ i * |p₀ i * phi i| * (p₀ i * p₁ i - H₁) ^ 2 := by
            rw [abs_mul]
            ring
          _ ≤ w₀ i * B * (p₀ i * p₁ i - H₁) ^ 2 := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hphi i) (hw₀ i)) (sq_nonneg _)
      _ = B * ∑ i, w₀ i * (p₀ i * p₁ i - H₁) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ B * D := mul_le_mul_of_nonneg_left hdefect hB
  calc
    (H₀ * H₁)⁻¹ *
        |∑ i, w₀ i * p₀ i * phi i * (p₀ i * p₁ i - H₁) ^ 2| ≤
        (H₀ * H₁)⁻¹ * (B * D) := by
      gcongr
    _ = B * D / (H₀ * H₁) := by ring

/-- Arbitrary-degree coefficient-increment estimate.  The hypotheses are the
three consecutive monic orthogonality systems, the two multiplicative weight
updates, a bound for the squared product defect, and a displayed left inverse
of the final moment Gram matrix. -/
theorem general_coefficient_increment_bound
    {r : ℕ} {lam w₀ w₁ w₂ : ι → ℝ}
    {c₀ c₁ c₂ : Fin r → ℝ} {H₀ H₁ B D : ℝ}
    {R : Matrix (Fin r) (Fin r) ℝ}
    (hupdate₀ : ∀ i,
      w₁ i = w₀ i * generalMonicEval r c₀ (lam i) ^ 2 / H₀)
    (hupdate₁ : ∀ i,
      w₂ i = w₁ i * generalMonicEval r c₁ (lam i) ^ 2 / H₁)
    (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (horth₀ : ∀ j : Fin r,
      ∑ i, w₀ i * generalMonicEval r c₀ (lam i) * lam i ^ (j : ℕ) = 0)
    (horth₁ : ∀ j : Fin r,
      ∑ i, w₁ i * generalMonicEval r c₁ (lam i) * lam i ^ (j : ℕ) = 0)
    (horth₂ : ∀ j : Fin r,
      ∑ i, w₂ i * generalMonicEval r c₂ (lam i) * lam i ^ (j : ℕ) = 0)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (hB : 0 ≤ B)
    (hEval : ∀ i (j : Fin r),
      |generalMonicEval r c₀ (lam i) * lam i ^ (j : ℕ)| ≤ B)
    (hD : 0 ≤ D)
    (hdefect : ∑ i, w₀ i *
      (generalMonicEval r c₀ (lam i) * generalMonicEval r c₁ (lam i) - H₁) ^ 2 ≤ D)
    (hleft : R * finiteMomentGram r lam w₂ = 1) (j : Fin r) :
    |c₂ j - c₀ j| ≤ matrixAbsSum R * (B * D / (H₀ * H₁)) := by
  let p₀ : ι → ℝ := fun i ↦ generalMonicEval r c₀ (lam i)
  let p₁ : ι → ℝ := fun i ↦ generalMonicEval r c₁ (lam i)
  let p₂ : ι → ℝ := fun i ↦ generalMonicEval r c₂ (lam i)
  let e : Fin r → ℝ := fun k ↦ ∑ i, w₂ i * (p₂ i - p₀ i) * lam i ^ (k : ℕ)
  have heq : (finiteMomentGram r lam w₂).mulVec (c₂ - c₀) = e := by
    simpa [e, p₀, p₂] using
      generalMonicCoeffDiff_moment_equations r lam w₂ c₂ c₀
  have hE : 0 ≤ B * D / (H₀ * H₁) := by positivity
  have he (k : Fin r) : |e k| ≤ B * D / (H₀ * H₁) := by
    apply general_double_orthogonality_abs_le hupdate₀ hupdate₁ hH₀ hH₁
      (horth₀ k) (horth₁ k) (horth₂ k) hw₀ hB (hEval · k) hD hdefect
  have hsolve := coefficient_abs_le_of_leftInverse hleft heq hE he j
  simpa only [Pi.sub_apply] using hsolve

/-- Energy-increment specialization of `general_coefficient_increment_bound`.
This is the form used for restarted CG, where the exact variance identity says
that the squared defect is `H₁ * (H₁ - H₀)`. -/
theorem general_coefficient_increment_bound_of_variance
    {r : ℕ} {lam w₀ w₁ w₂ : ι → ℝ}
    {c₀ c₁ c₂ : Fin r → ℝ} {H₀ H₁ B : ℝ}
    {R : Matrix (Fin r) (Fin r) ℝ}
    (hupdate₀ : ∀ i,
      w₁ i = w₀ i * generalMonicEval r c₀ (lam i) ^ 2 / H₀)
    (hupdate₁ : ∀ i,
      w₂ i = w₁ i * generalMonicEval r c₁ (lam i) ^ 2 / H₁)
    (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (horth₀ : ∀ j : Fin r,
      ∑ i, w₀ i * generalMonicEval r c₀ (lam i) * lam i ^ (j : ℕ) = 0)
    (horth₁ : ∀ j : Fin r,
      ∑ i, w₁ i * generalMonicEval r c₁ (lam i) * lam i ^ (j : ℕ) = 0)
    (horth₂ : ∀ j : Fin r,
      ∑ i, w₂ i * generalMonicEval r c₂ (lam i) * lam i ^ (j : ℕ) = 0)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (hB : 0 ≤ B)
    (hEval : ∀ i (j : Fin r),
      |generalMonicEval r c₀ (lam i) * lam i ^ (j : ℕ)| ≤ B)
    (hvariance : ∑ i, w₀ i *
      (generalMonicEval r c₀ (lam i) * generalMonicEval r c₁ (lam i) - H₁) ^ 2 =
        H₁ * (H₁ - H₀))
    (hmono : H₀ ≤ H₁)
    (hleft : R * finiteMomentGram r lam w₂ = 1) (j : Fin r) :
    |c₂ j - c₀ j| ≤
      matrixAbsSum R * (B / H₀ * (H₁ - H₀)) := by
  have h := general_coefficient_increment_bound hupdate₀ hupdate₁ hH₀ hH₁
    horth₀ horth₁ horth₂ hw₀ hB hEval
    (mul_nonneg hH₁.le (sub_nonneg.mpr hmono)) (le_of_eq hvariance)
    hleft j
  calc
    |c₂ j - c₀ j| ≤
        matrixAbsSum R * (B * (H₁ * (H₁ - H₀)) / (H₀ * H₁)) := h
    _ = matrixAbsSum R * (B / H₀ * (H₁ - H₀)) := by
      field_simp [hH₀.ne', hH₁.ne']

end

end ProofProject
