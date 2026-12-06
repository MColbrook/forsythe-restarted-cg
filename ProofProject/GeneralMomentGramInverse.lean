module

public import ProofProject.GeneralCoefficientStep

@[expose] public section


/-!
# Uniform inverse bounds for finite moment Gram matrices

This module supplies the compactness argument used after the degree-independent
coefficient step.  It also records a Vandermonde criterion for positive
definiteness: an `r`-dimensional monomial Gram matrix is nonsingular as soon as
`r` distinct nodes carry positive weight.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Set

variable {ι : Type*} [Fintype ι]

/-- The moment Gram quadratic form is the weighted square of polynomial
evaluation. -/
theorem finiteMomentGram_dotProduct_mulVec
    (r : ℕ) (lam w : ι → ℝ) (c : Fin r → ℝ) :
    c ⬝ᵥ (finiteMomentGram r lam w).mulVec c =
      ∑ i, w i * lowerPolynomialEval c (lam i) ^ 2 := by
  simp only [dotProduct, finiteMomentGram_mulVec]
  calc
    (∑ j : Fin r, c j *
        (∑ i : ι, w i * lowerPolynomialEval c (lam i) *
          lam i ^ (j : ℕ))) =
        ∑ j : Fin r, ∑ i : ι,
          c j * (w i * lowerPolynomialEval c (lam i) *
            lam i ^ (j : ℕ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    _ = ∑ i : ι, ∑ j : Fin r,
        c j * (w i * lowerPolynomialEval c (lam i) *
          lam i ^ (j : ℕ)) := Finset.sum_comm
    _ = ∑ i, w i * lowerPolynomialEval c (lam i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        (∑ j : Fin r, c j *
            (w i * lowerPolynomialEval c (lam i) * lam i ^ (j : ℕ))) =
            w i * lowerPolynomialEval c (lam i) *
              (∑ j : Fin r, c j * lam i ^ (j : ℕ)) := by
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = w i * lowerPolynomialEval c (lam i) ^ 2 := by
          rw [show (∑ j : Fin r, c j * lam i ^ (j : ℕ)) =
            lowerPolynomialEval c (lam i) from rfl]
          ring

/-- A finite moment Gram matrix is symmetric. -/
theorem finiteMomentGram_isSymm (r : ℕ) (lam w : ι → ℝ) :
    (finiteMomentGram r lam w).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro j k
  simp only [finiteMomentGram]
  congr 1
  funext i
  rw [add_comm]

/-- Positive definiteness from any selected subsystem of `r` distinct nodes
with positive weights.  Other weights only need to be nonnegative. -/
theorem finiteMomentGram_posDef_of_positive_subsystem
    {r : ℕ} (lam w : ι → ℝ) (node : Fin r → ι)
    (hnodes : Function.Injective (lam ∘ node))
    (hw : ∀ i, 0 ≤ w i) (hnodew : ∀ j, 0 < w (node j)) :
    (finiteMomentGram r lam w).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · simpa [Matrix.isHermitian_iff_isSymm] using
      finiteMomentGram_isSymm r lam w
  · intro c hc
    change 0 < c ⬝ᵥ (finiteMomentGram r lam w).mulVec c
    rw [finiteMomentGram_dotProduct_mulVec]
    have hexists : ∃ j : Fin r,
        lowerPolynomialEval c (lam (node j)) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hc
      apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hnodes
      intro j
      simpa [lowerPolynomialEval, Function.comp_apply] using hnone j
    obtain ⟨j, hj⟩ := hexists
    apply Finset.sum_pos'
    · intro i _
      exact mul_nonneg (hw i) (sq_nonneg _)
    · exact ⟨node j, Finset.mem_univ _,
        mul_pos (hnodew j) (sq_pos_of_ne_zero hj)⟩

/-- Determinant form of the preceding positive-subsystem criterion. -/
theorem finiteMomentGram_det_ne_zero_of_positive_subsystem
    {r : ℕ} (lam w : ι → ℝ) (node : Fin r → ι)
    (hnodes : Function.Injective (lam ∘ node))
    (hw : ∀ i, 0 ≤ w i) (hnodew : ∀ j, 0 < w (node j)) :
    (finiteMomentGram r lam w).det ≠ 0 := by
  have hunit : IsUnit (finiteMomentGram r lam w) :=
    (finiteMomentGram_posDef_of_positive_subsystem lam w node hnodes hw hnodew).isUnit
  exact isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det (finiteMomentGram r lam w)).mp hunit)

/-- With fixed nodes, the finite moment Gram matrix depends continuously on
the weights. -/
theorem continuous_finiteMomentGram (r : ℕ) (lam : ι → ℝ) :
    Continuous (fun w : ι → ℝ ↦ finiteMomentGram r lam w) := by
  apply continuous_matrix
  intro j k
  unfold finiteMomentGram
  apply continuous_finsetSum
  intro i _
  exact (continuous_apply i).mul continuous_const

/-- The elementary entrywise matrix envelope is continuous. -/
theorem continuous_matrixAbsSum
    {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (matrixAbsSum : Matrix m n ℝ → ℝ) := by
  unfold matrixAbsSum
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp (continuous_apply i)).abs

/-- The nonsingular inverse of a moment Gram matrix depends continuously on
the weights at every nonsingular weight. -/
theorem continuousAt_finiteMomentGram_inv
    {r : ℕ} (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) :
    ContinuousAt (fun v : ι → ℝ ↦ (finiteMomentGram r lam v)⁻¹) w := by
  exact (continuousAt_matrix_inv (finiteMomentGram r lam w)
    (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)).comp
      (continuous_finiteMomentGram r lam).continuousAt

/-- The inverse envelope is continuous on any set of nonsingular weights. -/
theorem continuousOn_matrixAbsSum_finiteMomentGram_inv
    {r : ℕ} (lam : ι → ℝ) {K : Set (ι → ℝ)}
    (hdet : ∀ w ∈ K, (finiteMomentGram r lam w).det ≠ 0) :
    ContinuousOn
      (fun w : ι → ℝ ↦ matrixAbsSum (finiteMomentGram r lam w)⁻¹) K := by
  intro w hw
  exact ((continuous_matrixAbsSum (m := Fin r) (n := Fin r)).continuousAt.comp
    (continuousAt_finiteMomentGram_inv lam (hdet w hw))).continuousWithinAt

/-- Uniform finite-moment inverse bound on a compact regular set.  The
displayed inverse is directly suitable for `general_coefficient_increment_bound`.
-/
theorem exists_uniform_finiteMomentGram_inverse_bound
    {r : ℕ} (lam : ι → ℝ) {K : Set (ι → ℝ)}
    (hK : IsCompact K)
    (hdet : ∀ w ∈ K, (finiteMomentGram r lam w).det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ K,
      (finiteMomentGram r lam w)⁻¹ * finiteMomentGram r lam w = 1 ∧
      matrixAbsSum (finiteMomentGram r lam w)⁻¹ ≤ C := by
  have hcont := continuousOn_matrixAbsSum_finiteMomentGram_inv lam hdet
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro w hw
  constructor
  · exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet w hw))
  · exact (hM (mem_image_of_mem _ hw)).trans (le_max_right _ _)

/-- Compact uniform inverse bound when every weight has some (possibly
weight-dependent) subsystem of `r` distinct positively weighted nodes. -/
theorem exists_uniform_finiteMomentGram_inverse_bound_of_pointwise_positive_subsystem
    {r : ℕ} (lam : ι → ℝ) {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hw : ∀ w ∈ K, ∀ i, 0 ≤ w i)
    (hsubsystem : ∀ w ∈ K, ∃ node : Fin r → ι,
      Function.Injective (lam ∘ node) ∧ ∀ j, 0 < w (node j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ K,
      (finiteMomentGram r lam w)⁻¹ * finiteMomentGram r lam w = 1 ∧
      matrixAbsSum (finiteMomentGram r lam w)⁻¹ ≤ C := by
  apply exists_uniform_finiteMomentGram_inverse_bound lam hK
  intro w hwK
  obtain ⟨node, hnodes, hnodew⟩ := hsubsystem w hwK
  exact finiteMomentGram_det_ne_zero_of_positive_subsystem
    lam w node hnodes (hw w hwK) hnodew

/-- Compact uniform inverse bound when one fixed set of `r` distinct nodes
stays positively weighted throughout the compact set. -/
theorem exists_uniform_finiteMomentGram_inverse_bound_of_positive_subsystem
    {r : ℕ} (lam : ι → ℝ) {K : Set (ι → ℝ)} (node : Fin r → ι)
    (hK : IsCompact K) (hnodes : Function.Injective (lam ∘ node))
    (hw : ∀ w ∈ K, ∀ i, 0 ≤ w i)
    (hnodew : ∀ w ∈ K, ∀ j, 0 < w (node j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ K,
      (finiteMomentGram r lam w)⁻¹ * finiteMomentGram r lam w = 1 ∧
      matrixAbsSum (finiteMomentGram r lam w)⁻¹ ≤ C := by
  apply exists_uniform_finiteMomentGram_inverse_bound_of_pointwise_positive_subsystem
    lam hK hw
  intro w hwK
  exact ⟨node, hnodes, hnodew w hwK⟩

end

end ProofProject
