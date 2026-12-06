module

public import ProofProject.SpectralParametricLiteralKernel

@[expose] public section


/-!
# Basis-independent finite reproducing kernels

This module supplies the linear-algebra bridge needed to identify
the adapted block kernel with the ordinary polynomial reproducing kernel
on the punctured elevation chart.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 3000000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Gram matrix of an arbitrary finite family of real-valued basis
functions. -/
def finiteBasisGram (weight : ι → ℝ) (basis : ι → κ → ℝ) :
    Matrix κ κ ℝ :=
  fun j k ↦ ∑ i, weight i * basis i j * basis i k

/-- Inverse-Gram kernel in an arbitrary finite basis. -/
def finiteBasisKernelValue (weight : ι → ℝ) (basis : ι → κ → ℝ)
    (left evaluation : κ → ℝ) : ℝ :=
  left ⬝ᵥ (finiteBasisGram weight basis)⁻¹.mulVec evaluation

/-- The inverse-Gram kernel reproduces every member of the chosen basis. -/
theorem finiteBasisKernelValue_moment
    (weight : ι → ℝ) (basis : ι → κ → ℝ) (evaluation : κ → ℝ)
    (hdet : (finiteBasisGram weight basis).det ≠ 0) (j : κ) :
    ∑ i, weight i *
        finiteBasisKernelValue weight basis (basis i) evaluation * basis i j =
      evaluation j := by
  let G := finiteBasisGram weight basis
  let c := G⁻¹.mulVec evaluation
  have hsolve : G.mulVec c = evaluation := by
    calc
      G.mulVec c = (G * G⁻¹).mulVec evaluation := by
        exact Matrix.mulVec_mulVec evaluation G G⁻¹
      _ = evaluation := by
        rw [Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec]
  rw [← congrFun hsolve j]
  unfold finiteBasisKernelValue dotProduct Matrix.mulVec
  change (∑ i, weight i * (∑ k, basis i k * c k) * basis i j) =
    ∑ k, (∑ i, weight i * basis i j * basis i k) * c k
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _hk
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-! ## The adapted polynomial basis -/

/-- Evaluation of the adapted basis
`(1-t/right)t^j` together with `(t/right)^r`. -/
def adaptedPolynomialBasisEvaluation (r : ℕ) (right t : ℝ) :
    Fin r ⊕ Unit → ℝ :=
  Sum.elim (fun j ↦ (1 - t / right) * t ^ (j : ℕ))
    (fun _ ↦ (t / right) ^ r)

/-- The polynomial represented by the inverse adapted-Gram coefficient
vector at `g`. -/
def adaptedFiniteReproducingKernelPolynomial (r : ℕ)
    (lam weight : ι → ℝ) (right g : ℝ) : ℝ[X] :=
  let basis := fun i : ι ↦
    adaptedPolynomialBasisEvaluation r right (lam i)
  let c := (finiteBasisGram weight basis)⁻¹.mulVec
    (adaptedPolynomialBasisEvaluation r right g)
  (∑ j : Fin r,
      C (c (Sum.inl j)) * (C 1 - C right⁻¹ * X) * X ^ (j : ℕ)) +
    C (c (Sum.inr ())) * (C right⁻¹ * X) ^ r

/-- Evaluation of the displayed adapted-basis polynomial is the abstract
inverse-Gram kernel value. -/
theorem adaptedFiniteReproducingKernelPolynomial_eval
    (r : ℕ) (lam weight : ι → ℝ) (right g t : ℝ)
    (hright : right ≠ 0) :
    (adaptedFiniteReproducingKernelPolynomial r lam weight right g).eval t =
      finiteBasisKernelValue weight
        (fun i ↦ adaptedPolynomialBasisEvaluation r right (lam i))
        (adaptedPolynomialBasisEvaluation r right t)
        (adaptedPolynomialBasisEvaluation r right g) := by
  let basis := fun i : ι ↦
    adaptedPolynomialBasisEvaluation r right (lam i)
  let c := (finiteBasisGram weight basis)⁻¹.mulVec
    (adaptedPolynomialBasisEvaluation r right g)
  unfold adaptedFiniteReproducingKernelPolynomial
  dsimp only
  simp only [eval_add, eval_finsetSum, eval_mul, eval_C, eval_sub,
    eval_X, eval_pow]
  unfold finiteBasisKernelValue dotProduct
  change
    (∑ j : Fin r, c (Sum.inl j) * (1 - right⁻¹ * t) * t ^ (j : ℕ)) +
        c (Sum.inr ()) * (right⁻¹ * t) ^ r =
      ∑ k : Fin r ⊕ Unit,
        adaptedPolynomialBasisEvaluation r right t k * c k
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _hj
    simp only [adaptedPolynomialBasisEvaluation, Sum.elim_inl]
    field_simp [hright]
  · simp only [adaptedPolynomialBasisEvaluation, Sum.elim_inr,
      Finset.univ_unique, Finset.sum_singleton]
    field_simp [hright]

/-- The adapted inverse-Gram kernel has degree at most `r`. -/
theorem adaptedFiniteReproducingKernelPolynomial_natDegree_lt
    (r : ℕ) (lam weight : ι → ℝ) (right g : ℝ) :
    (adaptedFiniteReproducingKernelPolynomial r lam weight right g).natDegree <
      r + 1 := by
  let basis := fun i : ι ↦
    adaptedPolynomialBasisEvaluation r right (lam i)
  let c := (finiteBasisGram weight basis)⁻¹.mulVec
    (adaptedPolynomialBasisEvaluation r right g)
  unfold adaptedFiniteReproducingKernelPolynomial
  dsimp only
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  apply max_lt
  · apply lt_of_le_of_lt
      (natDegree_sum_le_of_forall_le Finset.univ _ (n := r) (by
        intro j _hj
        calc
          (C (c (Sum.inl j)) * (C 1 - C right⁻¹ * X) *
              X ^ (j : ℕ)).natDegree ≤
              (C (c (Sum.inl j)) * (C 1 - C right⁻¹ * X)).natDegree +
                (X ^ (j : ℕ)).natDegree := natDegree_mul_le
          _ ≤ ((C (c (Sum.inl j))).natDegree +
                (C 1 - C right⁻¹ * X).natDegree) + (j : ℕ) := by
              gcongr
              · exact natDegree_mul_le
              · rw [natDegree_X_pow]
          _ ≤ (0 + 1) + (j : ℕ) := by
              gcongr
              · exact (natDegree_C _).le
              · exact (natDegree_sub_le _ _).trans (by
                  apply max_le
                  · exact (natDegree_C _).le.trans (by omega)
                  · exact natDegree_mul_le.trans (by
                      rw [natDegree_X]
                      exact Nat.add_le_add_right (natDegree_C _).le 1))
          _ ≤ r := by omega))
    omega
  · calc
      (C (c (Sum.inr ())) * (C right⁻¹ * X) ^ r).natDegree ≤
          (C (c (Sum.inr ()))).natDegree +
            ((C right⁻¹ * X) ^ r).natDegree := natDegree_mul_le
      _ ≤ 0 + r := by
        gcongr
        · exact (natDegree_C _).le
        · calc
            ((C right⁻¹ * X) ^ r).natDegree ≤
                r * (C right⁻¹ * X).natDegree := natDegree_pow_le
            _ ≤ r * 1 := Nat.mul_le_mul_left _
              (natDegree_mul_le.trans (by
                rw [natDegree_X]
                exact Nat.add_le_add_right (natDegree_C _).le 1))
            _ = r := Nat.mul_one _
      _ < r + 1 := by omega

/-- The adapted polynomial kernel reproduces each adapted basis function. -/
theorem adaptedFiniteReproducingKernelPolynomial_basis_moment
    (r : ℕ) (lam weight : ι → ℝ) (right g : ℝ)
    (hright : right ≠ 0)
    (hdet : (finiteBasisGram weight
      (fun i ↦ adaptedPolynomialBasisEvaluation r right (lam i))).det ≠ 0)
    (b : Fin r ⊕ Unit) :
    ∑ i, weight i *
        (adaptedFiniteReproducingKernelPolynomial r lam weight right g).eval
          (lam i) *
        adaptedPolynomialBasisEvaluation r right (lam i) b =
      adaptedPolynomialBasisEvaluation r right g b := by
  have h := finiteBasisKernelValue_moment weight
    (fun i ↦ adaptedPolynomialBasisEvaluation r right (lam i))
    (adaptedPolynomialBasisEvaluation r right g) hdet b
  simpa only [adaptedFiniteReproducingKernelPolynomial_eval
    r lam weight right g _ hright] using h

/-- Reproduction of the adapted basis implies reproduction of every
monomial through degree `r`. -/
theorem adapted_basis_moments_imply_monomial_moments
    (r : ℕ) (lam weight : ι → ℝ) (right g : ℝ) (K : ℝ[X])
    (hright : right ≠ 0)
    (hmoment : ∀ b : Fin r ⊕ Unit,
      ∑ i, weight i * K.eval (lam i) *
          adaptedPolynomialBasisEvaluation r right (lam i) b =
        adaptedPolynomialBasisEvaluation r right g b) :
    ∀ j : Fin (r + 1),
      ∑ i, weight i * K.eval (lam i) * lam i ^ (j : ℕ) =
        g ^ (j : ℕ) := by
  let M : ℕ → ℝ := fun k ↦
    ∑ i, weight i * K.eval (lam i) * lam i ^ k
  have hbaseRaw := hmoment (Sum.inr ())
  change (∑ i, weight i * K.eval (lam i) * (lam i / right) ^ r) =
      (g / right) ^ r at hbaseRaw
  have hbase : M r = g ^ r := by
    have hbaseDiv : M r / right ^ r = g ^ r / right ^ r := by
      rw [← div_pow, ← hbaseRaw]
      unfold M
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    exact (div_left_inj' (pow_ne_zero r hright)).mp hbaseDiv
  have hstep (k : ℕ) (hk : k < r) (ih : M (k + 1) = g ^ (k + 1)) :
      M k = g ^ k := by
    let j : Fin r := ⟨k, hk⟩
    have hraw := hmoment (Sum.inl j)
    change (∑ i, weight i * K.eval (lam i) *
        ((1 - lam i / right) * lam i ^ k)) =
      (1 - g / right) * g ^ k at hraw
    have hleft :
        (∑ i, weight i * K.eval (lam i) *
            ((1 - lam i / right) * lam i ^ k)) =
          M k - M (k + 1) / right := by
      calc
        (∑ i, weight i * K.eval (lam i) *
            ((1 - lam i / right) * lam i ^ k)) =
            ∑ i, (weight i * K.eval (lam i) * lam i ^ k -
              (weight i * K.eval (lam i) * lam i ^ (k + 1)) / right) := by
                apply Finset.sum_congr rfl
                intro i _hi
                rw [pow_succ]
                field_simp [hright]
        _ = M k - M (k + 1) / right := by
          rw [Finset.sum_sub_distrib, Finset.sum_div]
    have hrightFormula :
        (1 - g / right) * g ^ k =
          g ^ k - g ^ (k + 1) / right := by
      rw [pow_succ]
      field_simp [hright]
    have hrel : M k - M (k + 1) / right =
        g ^ k - g ^ (k + 1) / right :=
      hleft.symm.trans (hraw.trans hrightFormula)
    rw [ih] at hrel
    linarith
  intro j
  exact Nat.decreasingInduction
    (motive := fun k _hk ↦ M k = g ^ k)
    (fun k hk ih ↦ hstep k hk ih) hbase (Nat.le_of_lt_succ j.isLt)

/-! ## A bounded node list with one appended far node -/

def adaptedSnocWeight {m : ℕ} (boundedWeight : Fin m → ℝ)
    (farWeight : ℝ) : Fin (m + 1) → ℝ :=
  Fin.lastCases farWeight boundedWeight

def adaptedSnocRoot {m : ℕ} (root : Fin m → ℝ) (right : ℝ) :
    Fin (m + 1) → ℝ :=
  Fin.snoc root right

def adaptedSnocOldGram (r : ℕ) {m : ℕ} (root : Fin m → ℝ)
    (boundedWeight : Fin m → ℝ) (right : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  fun j k ↦ ∑ i, boundedWeight i *
    adaptedPolynomialBasisEvaluation r right (root i) (Sum.inl j) *
    adaptedPolynomialBasisEvaluation r right (root i) (Sum.inl k)

def adaptedSnocCross (r : ℕ) {m : ℕ} (root : Fin m → ℝ)
    (boundedWeight : Fin m → ℝ) (right : ℝ) : Fin r → ℝ :=
  fun j ↦ ∑ i, boundedWeight i *
    adaptedPolynomialBasisEvaluation r right (root i) (Sum.inl j) *
    adaptedPolynomialBasisEvaluation r right (root i) (Sum.inr ())

def adaptedSnocLast (r : ℕ) {m : ℕ} (root : Fin m → ℝ)
    (boundedWeight : Fin m → ℝ) (right farWeight : ℝ) : ℝ :=
  (∑ i, boundedWeight i *
    adaptedPolynomialBasisEvaluation r right (root i) (Sum.inr ()) ^ 2) +
    farWeight

/-- The arbitrary-basis Gram matrix of a bounded node list followed by its
far node is exactly the block Gram. -/
theorem finiteBasisGram_adaptedSnoc_eq_block
    (r : ℕ) {m : ℕ} (root : Fin m → ℝ) (boundedWeight : Fin m → ℝ)
    (right farWeight : ℝ) (hright : right ≠ 0) :
    finiteBasisGram (adaptedSnocWeight boundedWeight farWeight)
        (fun i ↦ adaptedPolynomialBasisEvaluation r right
          (adaptedSnocRoot root right i)) =
      reproducingKernelBlockGram
        (adaptedSnocOldGram r root boundedWeight right)
        (adaptedSnocCross r root boundedWeight right)
        (adaptedSnocLast r root boundedWeight right farWeight) := by
  ext j k
  rcases j with j | j <;> rcases k with k | k
  · simp [finiteBasisGram, adaptedSnocWeight, adaptedSnocRoot,
      reproducingKernelBlockGram, adaptedSnocOldGram,
      adaptedPolynomialBasisEvaluation, Fin.sum_univ_castSucc, hright]
  · cases k
    simp [finiteBasisGram, adaptedSnocWeight, adaptedSnocRoot,
      reproducingKernelBlockGram, reproducingKernelCrossColumn,
      adaptedSnocCross, adaptedPolynomialBasisEvaluation,
      Fin.sum_univ_castSucc, hright]
  · cases j
    simp [finiteBasisGram, adaptedSnocWeight, adaptedSnocRoot,
      reproducingKernelBlockGram, reproducingKernelCrossRow,
      adaptedSnocCross, adaptedPolynomialBasisEvaluation,
      Fin.sum_univ_castSucc, hright, mul_comm]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  · cases j
    cases k
    simp [finiteBasisGram, adaptedSnocWeight, adaptedSnocRoot,
      reproducingKernelBlockGram, reproducingKernelLastBlock,
      adaptedSnocLast, adaptedPolynomialBasisEvaluation,
      Fin.sum_univ_castSucc, hright]
    apply Finset.sum_congr rfl
    intro i _hi
    ring

/-- The block kernel is the arbitrary-basis kernel for the appended
finite measure. -/
theorem reproducingKernelBlockValue_adaptedSnoc_eq_finiteBasisKernelValue
    (r : ℕ) {m : ℕ} (root : Fin m → ℝ) (boundedWeight : Fin m → ℝ)
    (right farWeight t g : ℝ) (hright : right ≠ 0) :
    reproducingKernelBlockValue
        (adaptedSnocOldGram r root boundedWeight right)
        (adaptedSnocCross r root boundedWeight right)
        (adaptedSnocLast r root boundedWeight right farWeight)
        (fun j ↦ adaptedPolynomialBasisEvaluation r right t (Sum.inl j))
        (fun j ↦ adaptedPolynomialBasisEvaluation r right g (Sum.inl j))
        (adaptedPolynomialBasisEvaluation r right t (Sum.inr ()))
        (adaptedPolynomialBasisEvaluation r right g (Sum.inr ())) =
      finiteBasisKernelValue (adaptedSnocWeight boundedWeight farWeight)
        (fun i ↦ adaptedPolynomialBasisEvaluation r right
          (adaptedSnocRoot root right i))
        (adaptedPolynomialBasisEvaluation r right t)
        (adaptedPolynomialBasisEvaluation r right g) := by
  unfold reproducingKernelBlockValue finiteBasisKernelValue
  rw [finiteBasisGram_adaptedSnoc_eq_block r root boundedWeight right
    farWeight hright]
  rfl

/-- Nonsingularity of the old block and its scalar Schur complement gives
nonsingularity of the full block Gram. -/
theorem reproducingKernelBlockGram_det_ne_zero
    (G : Matrix κ κ ℝ) (b : κ → ℝ) (c : ℝ)
    (hG : G.det ≠ 0)
    (hsigma : reproducingKernelSchurScalar G b c ≠ 0) :
    (reproducingKernelBlockGram G b c).det ≠ 0 := by
  let B := reproducingKernelCrossColumn b
  let C := reproducingKernelCrossRow b
  let D := reproducingKernelLastBlock c
  letI : Invertible G :=
    Matrix.invertibleOfIsUnitDet G (isUnit_iff_ne_zero.mpr hG)
  have hschur : D - C * ⅟G * B =
      reproducingKernelLastBlock (reproducingKernelSchurScalar G b c) := by
    ext u v
    cases u
    cases v
    simp [D, C, B, reproducingKernelLastBlock,
      reproducingKernelCrossRow, reproducingKernelCrossColumn,
      reproducingKernelSchurScalar, Matrix.mul_apply, dotProduct]
    let A : Matrix κ κ ℝ := G⁻¹
    change (∑ j, (∑ i, b i * A i j) * b j) =
      ∑ i, b i * ∑ j, A i j * b j
    calc
      (∑ j, (∑ i, b i * A i j) * b j) =
          ∑ j, ∑ i, b i * A i j * b j := by
        apply Finset.sum_congr rfl
        intro j _hj
        rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, b i * A i j * b j := Finset.sum_comm
      _ = ∑ i, b i * ∑ j, A i j * b j := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _hj
        ring
  unfold reproducingKernelBlockGram
  rw [show reproducingKernelCrossColumn b = B by rfl,
    show reproducingKernelCrossRow b = C by rfl,
    show reproducingKernelLastBlock c = D by rfl,
    Matrix.det_fromBlocks₁₁, hschur]
  exact mul_ne_zero hG (by
    simpa [reproducingKernelLastBlock] using hsigma)

/-- Basis independence in the exact form needed by the Gram matrix reduction: if a polynomial
has the ordinary monomial reproducing moments of the appended measure, then
the adapted block kernel is its evaluation. -/
theorem reproducingKernelBlockValue_adaptedSnoc_eq_polynomial_eval
    (r : ℕ) {m : ℕ} (root : Fin m → ℝ) (boundedWeight : Fin m → ℝ)
    (right farWeight g t : ℝ) (K : ℝ[X])
    (hright : right ≠ 0)
    (hdetBasis : (finiteBasisGram
      (adaptedSnocWeight boundedWeight farWeight)
      (fun i ↦ adaptedPolynomialBasisEvaluation r right
        (adaptedSnocRoot root right i))).det ≠ 0)
    (hdetMonomial : (finiteMomentGram (r + 1)
      (adaptedSnocRoot root right)
      (adaptedSnocWeight boundedWeight farWeight)).det ≠ 0)
    (hKdegree : K.natDegree < r + 1)
    (hKmoment : ∀ j : Fin (r + 1),
      ∑ i, adaptedSnocWeight boundedWeight farWeight i *
          K.eval (adaptedSnocRoot root right i) *
          adaptedSnocRoot root right i ^ (j : ℕ) = g ^ (j : ℕ)) :
    reproducingKernelBlockValue
        (adaptedSnocOldGram r root boundedWeight right)
        (adaptedSnocCross r root boundedWeight right)
        (adaptedSnocLast r root boundedWeight right farWeight)
        (fun j ↦ adaptedPolynomialBasisEvaluation r right t (Sum.inl j))
        (fun j ↦ adaptedPolynomialBasisEvaluation r right g (Sum.inl j))
        (adaptedPolynomialBasisEvaluation r right t (Sum.inr ()))
        (adaptedPolynomialBasisEvaluation r right g (Sum.inr ())) =
      K.eval t := by
  let fullRoot := adaptedSnocRoot root right
  let fullWeight := adaptedSnocWeight boundedWeight farWeight
  let adaptedK := adaptedFiniteReproducingKernelPolynomial
    r fullRoot fullWeight right g
  have hAdaptedBasisMoment : ∀ b : Fin r ⊕ Unit,
      ∑ i, fullWeight i * adaptedK.eval (fullRoot i) *
          adaptedPolynomialBasisEvaluation r right (fullRoot i) b =
        adaptedPolynomialBasisEvaluation r right g b := by
    intro b
    exact adaptedFiniteReproducingKernelPolynomial_basis_moment
      r fullRoot fullWeight right g hright hdetBasis b
  have hAdaptedMoment : ∀ j : Fin (r + 1),
      ∑ i, fullWeight i * adaptedK.eval (fullRoot i) *
          fullRoot i ^ (j : ℕ) = g ^ (j : ℕ) :=
    adapted_basis_moments_imply_monomial_moments
      r fullRoot fullWeight right g adaptedK hright hAdaptedBasisMoment
  have hAdaptedEval :=
    spectralReproducingKernelOldBlockValue_eq_polynomial_eval
      (r + 1) fullRoot fullWeight g t adaptedK hdetMonomial
        (adaptedFiniteReproducingKernelPolynomial_natDegree_lt
          r fullRoot fullWeight right g) hAdaptedMoment
  have hKEval :=
    spectralReproducingKernelOldBlockValue_eq_polynomial_eval
      (r + 1) fullRoot fullWeight g t K hdetMonomial hKdegree hKmoment
  rw [reproducingKernelBlockValue_adaptedSnoc_eq_finiteBasisKernelValue
    r root boundedWeight right farWeight t g hright]
  rw [← adaptedFiniteReproducingKernelPolynomial_eval
    r fullRoot fullWeight right g t hright]
  exact hAdaptedEval.symm.trans hKEval

end

end ProofProject
