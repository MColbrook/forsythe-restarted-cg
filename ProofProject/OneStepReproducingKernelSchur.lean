module

public import ProofProject.FiniteReproducingKernel
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section


/-!
# The exact rank-one decomposition of a finite reproducing kernel

This is the finite-dimensional algebra in the Gram matrix reduction. A basis is split into an
old block and one last direction. Inverting its Gram matrix gives the old
kernel plus the rank-one Schur-complement term. The statement is independent
of the degree-elevation asymptotics and is reused by the actual restart-four
to restart-five family.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Column block containing the old/last cross moments. -/
def reproducingKernelCrossColumn (b : n → ℝ) : Matrix n Unit ℝ :=
  fun i _ ↦ b i

/-- Row block containing the old/last cross moments. -/
def reproducingKernelCrossRow (b : n → ℝ) : Matrix Unit n ℝ :=
  fun _ i ↦ b i

/-- The one-dimensional last/last Gram block. -/
def reproducingKernelLastBlock (c : ℝ) : Matrix Unit Unit ℝ :=
  fun _ _ ↦ c

/-- The full Gram matrix in the split basis. -/
def reproducingKernelBlockGram
    (G : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks G (reproducingKernelCrossColumn b)
    (reproducingKernelCrossRow b) (reproducingKernelLastBlock c)

/-- Evaluation vector in the split basis. -/
def reproducingKernelBlockEvaluation
    (v : n → ℝ) (phi : ℝ) : n ⊕ Unit → ℝ :=
  Sum.elim v (fun _ ↦ phi)

/-- Kernel value obtained by the inverse full Gram matrix. -/
def reproducingKernelBlockValue
    (G : Matrix n n ℝ) (b : n → ℝ) (c : ℝ)
    (vx vy : n → ℝ) (phix phiy : ℝ) : ℝ :=
  reproducingKernelBlockEvaluation vx phix ⬝ᵥ
    (reproducingKernelBlockGram G b c)⁻¹.mulVec
      (reproducingKernelBlockEvaluation vy phiy)

/-- The kernel contribution from the old block. -/
def reproducingKernelOldBlockValue
    (G : Matrix n n ℝ) (vx vy : n → ℝ) : ℝ :=
  vx ⬝ᵥ G⁻¹.mulVec vy

/-- Projection of the last basis vector onto the old block, evaluated at a
point whose old-basis evaluation vector is `v`. -/
def reproducingKernelLastProjection
    (G : Matrix n n ℝ) (b v : n → ℝ) : ℝ :=
  v ⬝ᵥ G⁻¹.mulVec b

/-- The same projection in the row orientation supplied by a general block
matrix.  It agrees with `reproducingKernelLastProjection` for symmetric
Gram matrices. -/
def reproducingKernelLastProjectionRight
    (G : Matrix n n ℝ) (b v : n → ℝ) : ℝ :=
  b ⬝ᵥ G⁻¹.mulVec v

/-- Evaluation of the orthogonalized last direction. -/
def reproducingKernelOrthogonalLast
    (G : Matrix n n ℝ) (b v : n → ℝ) (phi : ℝ) : ℝ :=
  phi - reproducingKernelLastProjection G b v

/-- Right-oriented evaluation of the orthogonalized last direction. -/
def reproducingKernelOrthogonalLastRight
    (G : Matrix n n ℝ) (b v : n → ℝ) (phi : ℝ) : ℝ :=
  phi - reproducingKernelLastProjectionRight G b v

/-- Squared norm of the orthogonalized last direction. -/
def reproducingKernelSchurScalar
    (G : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) : ℝ :=
  c - b ⬝ᵥ G⁻¹.mulVec b

private theorem reproducingKernelSchurMatrix_eq
    (G : Matrix n n ℝ) (b : n → ℝ) (c : ℝ) :
    reproducingKernelLastBlock c -
        reproducingKernelCrossRow b * G⁻¹ *
          reproducingKernelCrossColumn b =
      reproducingKernelLastBlock
        (reproducingKernelSchurScalar G b c) := by
  ext u v
  cases u
  cases v
  simp [reproducingKernelLastBlock, reproducingKernelCrossRow,
    reproducingKernelCrossColumn, reproducingKernelSchurScalar,
    Matrix.mul_apply, dotProduct]
  let A : Matrix n n ℝ := G⁻¹
  change (∑ j, (∑ i, b i * A i j) * b j) =
    ∑ i, b i * ∑ j, A i j * b j
  calc
    (∑ j, (∑ i, b i * A i j) * b j) =
        ∑ j, ∑ i, b i * A i j * b j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
    _ = ∑ i, ∑ j, b i * A i j * b j := Finset.sum_comm
    _ = ∑ i, b i * ∑ j, A i j * b j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring

private theorem reproducingKernel_four_sum_factor
    (A : Matrix n n ℝ) (b vx vy : n → ℝ) (z : ℝ) :
    (∑ x, vx x * ∑ x₁,
      (∑ x₂, (∑ x₃, A x x₃ * b x₃) * z * b x₂ * A x₂ x₁) *
        vy x₁) =
      (∑ x, vx x * ∑ x₃, A x x₃ * b x₃) * z *
        (∑ x₂, b x₂ * ∑ x₁, A x₂ x₁ * vy x₁) := by
  calc
    (∑ x, vx x * ∑ x₁,
        (∑ x₂, (∑ x₃, A x x₃ * b x₃) * z * b x₂ * A x₂ x₁) *
          vy x₁) =
        ∑ x, ∑ x₁, ∑ x₂, ∑ x₃,
          vx x * (A x x₃ * b x₃ * z * b x₂ * A x₂ x₁) * vy x₁ := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro x₁ hx₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x₂ hx₂
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x₃ hx₃
      ring
    _ = ∑ x, ∑ x₃, ∑ x₂, ∑ x₁,
        vx x * (A x x₃ * b x₃ * z * b x₂ * A x₂ x₁) * vy x₁ := by
      apply Finset.sum_congr rfl
      intro x hx
      calc
        (∑ x₁, ∑ x₂, ∑ x₃,
            vx x * (A x x₃ * b x₃ * z * b x₂ * A x₂ x₁) * vy x₁) =
            ∑ x₁, ∑ x₃, ∑ x₂,
              vx x * (A x x₃ * b x₃ * z * b x₂ * A x₂ x₁) * vy x₁ := by
          apply Finset.sum_congr rfl
          intro x₁ hx₁
          rw [Finset.sum_comm]
        _ = ∑ x₃, ∑ x₁, ∑ x₂,
              vx x * (A x x₃ * b x₃ * z * b x₂ * A x₂ x₁) * vy x₁ :=
          Finset.sum_comm
        _ = ∑ x₃, ∑ x₂, ∑ x₁,
              vx x * (A x x₃ * b x₃ * z * b x₂ * A x₂ x₁) * vy x₁ := by
          apply Finset.sum_congr rfl
          intro x₃ hx₃
          rw [Finset.sum_comm]
    _ = (∑ x, vx x * ∑ x₃, A x x₃ * b x₃) * z *
        (∑ x₂, b x₂ * ∑ x₁, A x₂ x₁ * vy x₁) := by
      have hp : (∑ x, vx x * ∑ x₃, A x x₃ * b x₃) =
          ∑ x, ∑ x₃, vx x * A x x₃ * b x₃ := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x₃ hx₃
        ring
      have hq : (∑ x₂, b x₂ * ∑ x₁, A x₂ x₁ * vy x₁) =
          ∑ x₂, ∑ x₁, b x₂ * A x₂ x₁ * vy x₁ := by
        apply Finset.sum_congr rfl
        intro x₂ hx₂
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x₁ hx₁
        ring
      rw [hp, hq]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro x₁ hx₁
      apply Finset.sum_congr rfl
      intro x₂ hx₂
      apply Finset.sum_congr rfl
      intro x₃ hx₃
      ring

private theorem reproducingKernel_negative_left_factor
    (A : Matrix n n ℝ) (b vx : n → ℝ) (z phi : ℝ) :
    (∑ x, vx x * -((∑ j, A x j * b j) * z * phi)) =
      -(∑ x, vx x * ∑ j, A x j * b j) * z * phi := by
  calc
    (∑ x, vx x * -((∑ j, A x j * b j) * z * phi)) =
        ∑ x, -(vx x * ∑ j, A x j * b j) * z * phi := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = (∑ x, -(vx x * ∑ j, A x j * b j)) * z * phi := by
      rw [Finset.sum_mul, Finset.sum_mul]
    _ = -(∑ x, vx x * ∑ j, A x j * b j) * z * phi := by
      rw [Finset.sum_neg_distrib]

private theorem reproducingKernel_right_factor
    (A : Matrix n n ℝ) (b vy : n → ℝ) (z : ℝ) :
    (∑ x, (∑ i, z * b i * A i x) * vy x) =
      z * (∑ i, b i * ∑ x, A i x * vy x) := by
  calc
    (∑ x, (∑ i, z * b i * A i x) * vy x) =
        ∑ x, ∑ i, z * b i * A i x * vy x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_mul]
    _ = ∑ i, ∑ x, z * b i * A i x * vy x := Finset.sum_comm
    _ = ∑ i, z * b i * ∑ x, A i x * vy x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = z * (∑ i, b i * ∑ x, A i x * vy x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- A one-direction extension of a nonsingular Gram matrix is
the old reproducing kernel plus one rank-one complementary term. -/
theorem reproducingKernelBlockValue_eq_old_add_rankOne
    (G : Matrix n n ℝ) (b : n → ℝ) (c : ℝ)
    (vx vy : n → ℝ) (phix phiy : ℝ)
    (hG : G.det ≠ 0)
    (hsigma : reproducingKernelSchurScalar G b c ≠ 0) :
    reproducingKernelBlockValue G b c vx vy phix phiy =
      reproducingKernelOldBlockValue G vx vy +
        reproducingKernelOrthogonalLast G b vx phix *
          reproducingKernelOrthogonalLastRight G b vy phiy /
            reproducingKernelSchurScalar G b c := by
  let B := reproducingKernelCrossColumn b
  let C := reproducingKernelCrossRow b
  let D := reproducingKernelLastBlock c
  let S := D - C * G⁻¹ * B
  have hS : S = reproducingKernelLastBlock
      (reproducingKernelSchurScalar G b c) := by
    exact reproducingKernelSchurMatrix_eq G b c
  letI iG : Invertible G :=
    Matrix.invertibleOfIsUnitDet G (isUnit_iff_ne_zero.mpr hG)
  have hSdet : S.det ≠ 0 := by
    rw [hS]
    simpa [reproducingKernelLastBlock] using hsigma
  letI iS : Invertible S :=
    Matrix.invertibleOfIsUnitDet S (isUnit_iff_ne_zero.mpr hSdet)
  let full := Matrix.fromBlocks G B C D
  letI iFull : Invertible full :=
    Matrix.fromBlocks₁₁Invertible G B C D
  have hSinv : (⅟ S) () () =
      (reproducingKernelSchurScalar G b c)⁻¹ := by
    change S⁻¹ () () = _
    rw [hS]
    simp [reproducingKernelLastBlock, Matrix.inv_def]
  have hSinvMatrix : ⅟S = reproducingKernelLastBlock
      (reproducingKernelSchurScalar G b c)⁻¹ := by
    ext u v
    cases u
    cases v
    exact hSinv
  have hGinv : ⅟G = G⁻¹ := rfl
  have hFullInv : full⁻¹ =
      Matrix.fromBlocks
        (⅟G + ⅟G * B * ⅟S * C * ⅟G)
        (-(⅟G * B * ⅟S))
        (-(⅟S * C * ⅟G))
        (⅟S) := by
    rw [← Matrix.invOf_eq_nonsing_inv]
    exact Matrix.invOf_fromBlocks₁₁_eq G B C D
  rw [hGinv, hSinvMatrix] at hFullInv
  unfold reproducingKernelBlockValue
  change reproducingKernelBlockEvaluation vx phix ⬝ᵥ
      full⁻¹.mulVec (reproducingKernelBlockEvaluation vy phiy) = _
  rw [hFullInv, Matrix.dotProduct_block]
  simp only [reproducingKernelBlockEvaluation, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  simp [reproducingKernelOldBlockValue,
    reproducingKernelOrthogonalLast, reproducingKernelOrthogonalLastRight,
    reproducingKernelLastProjection, reproducingKernelLastProjectionRight,
    reproducingKernelSchurScalar, B, C, D,
    reproducingKernelCrossColumn, reproducingKernelCrossRow,
    reproducingKernelLastBlock, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  rw [reproducingKernel_four_sum_factor]
  rw [reproducingKernel_negative_left_factor]
  rw [reproducingKernel_right_factor]
  ring

end

end ProofProject
