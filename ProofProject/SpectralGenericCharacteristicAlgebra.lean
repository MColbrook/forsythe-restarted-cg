module

public import ProofProject.SpectralParametricCriticalZeroSlice

@[expose] public section


/-!
# Dimension-independent characteristic algebra

This module isolates the finite-dimensional block calculation for the return map. The factor-normal block may have any finite dimension;
all nontrivial spectral information is compressed into the three-dimensional theta matrix.
-/

namespace ProofProject

noncomputable section

open Matrix Polynomial Set

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sum_neg_mul_neg_mul_div
    (a b : ι → ℝ) (c d : ℝ) :
    (∑ i, (-a i) * (-b i * c / d)) =
      c * (∑ i, a i * b i) / d := by
  calc
    (∑ i, (-a i) * (-b i * c / d)) =
        ∑ i, (a i * b i) * (c / d) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i, a i * b i) * (c / d) := by rw [Finset.sum_mul]
    _ = c * (∑ i, a i * b i) / d := by ring

private theorem sum_neg_mul_neg_div
    (a b : ι → ℝ) (d : ℝ) :
    (∑ i, (-a i) * (-b i / d)) =
      (∑ i, a i * b i) / d := by
  calc
    (∑ i, (-a i) * (-b i / d)) =
        ∑ i, (a i * b i) / d := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i, a i * b i) / d := by rw [Finset.sum_div]

/-- The `(a,B)` block of the scalar leading-field Jacobian. -/
def spectralGenericJ11 (q : ι → ℝ) :
    Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ :=
  fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr i, Sum.inl _ => q i
    | Sum.inr i, Sum.inr j => if i = j then 1 else 0

/-- Coupling from `(u,phi₋,phi₊)` into `(a,B)`. -/
def spectralGenericJ12 (k : ℝ) (W : ι → Fin 2 → ℝ) :
    Matrix (Fin 1 ⊕ ι) (Fin 3) ℝ :=
  fun i j ↦ match i with
    | Sum.inl _ => ![k, 0, 0] j
    | Sum.inr i => ![0, W i 0, W i 1] j

/-- Coupling from `(a,B)` into `(u,phi₋,phi₊)`. -/
def spectralGenericJ21 (p : ℝ) (D : Fin 2 → ι → ℝ) :
    Matrix (Fin 3) (Fin 1 ⊕ ι) ℝ :=
  fun i j ↦ match j with
    | Sum.inl _ => ![p, 0, 0] i
    | Sum.inr j => ![0, D 0 j, D 1 j] i

/-- The direct `(u,phi₋,phi₊)` block. -/
def spectralGenericJ22 (ac ell : Fin 2 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, ac 0, ac 1],
    ![ell 0, 0, 0],
    ![ell 1, 0, 0]]

/-- The full generic scalar leading-field Jacobian in the reordered
coordinates `(a,B;u,phi₋,phi₊)`. -/
def spectralGenericBlockJacobian
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ) :
    Matrix ((Fin 1 ⊕ ι) ⊕ Fin 3) ((Fin 1 ⊕ ι) ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks
    (spectralGenericJ11 q)
    (spectralGenericJ12 k W)
    (spectralGenericJ21 p D)
    (spectralGenericJ22 ac ell)

/-- The three-dimensional theta matrix obtained from the column-scaled
critical Jacobian. -/
def spectralGenericCriticalThetaMatrix
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let g := fun h ↦ ∑ i, D h i * q i
  let T := fun h j ↦ ∑ i, D h i * W i j
  ![![k * p + ac 0 * ell 0 + ac 1 * ell 1, ac 0, ac 1],
    ![k * g 0 + T 0 0 * ell 0 + T 0 1 * ell 1, T 0 0, T 0 1],
    ![k * g 1 + T 1 0 * ell 0 + T 1 1 * ell 1, T 1 0, T 1 1]]

/-- The monic polynomial predicted by the theta reduction. -/
def spectralGenericExpectedCharpoly
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ) : ℝ[X] :=
  (X - C 1) ^ (Fintype.card ι - 2) *
    (spectralGenericCriticalThetaMatrix
      k p q ac W ell D).charpoly.comp (X * (X - C 1))

/-- Dimension-independent Schur reduction.  The only hypotheses are that
the factor-normal block has at least two coordinates, as it does for every
restart length at least four. -/
theorem spectralGenericBlockJacobian_charpoly
    (k p : ℝ) (q : ι → ℝ) (ac : Fin 2 → ℝ)
    (W : ι → Fin 2 → ℝ) (ell : Fin 2 → ℝ)
    (D : Fin 2 → ι → ℝ)
    (hcard : 2 ≤ Fintype.card ι) :
    (spectralGenericBlockJacobian
      k p q ac W ell D).charpoly =
      spectralGenericExpectedCharpoly k p q ac W ell D := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinfinite : Set.Infinite ({0, 1} : Set ℝ)ᶜ :=
    (Set.toFinite ({0, 1} : Set ℝ)).infinite_compl
  apply hinfinite.mono
  intro t ht
  have ht' : t ≠ 0 ∧ t ≠ 1 := by simpa using ht
  have ht0 : t ≠ 0 := ht'.1
  have ht1 : t ≠ 1 := ht'.2
  let s : ℝ := t - 1
  have hs : s ≠ 0 := sub_ne_zero.mpr ht1
  let g : Fin 2 → ℝ := fun h ↦ ∑ i, D h i * q i
  let T : Fin 2 → Fin 2 → ℝ := fun h j ↦ ∑ i, D h i * W i j
  let A : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ :=
    fun i j ↦ match i, j with
      | Sum.inl _, Sum.inl _ => t
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr i, Sum.inl _ => -q i
      | Sum.inr i, Sum.inr j => if i = j then s else 0
  let Ainv : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ :=
    fun i j ↦ match i, j with
      | Sum.inl _, Sum.inl _ => 1 / t
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr i, Sum.inl _ => q i / (t * s)
      | Sum.inr i, Sum.inr j => if i = j then 1 / s else 0
  let B : Matrix (Fin 1 ⊕ ι) (Fin 3) ℝ :=
    -spectralGenericJ12 k W
  let Cb : Matrix (Fin 3) (Fin 1 ⊕ ι) ℝ :=
    -spectralGenericJ21 p D
  let D0 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.scalar (Fin 3) t - spectralGenericJ22 ac ell
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![s - p * k / t, -ac 0, -ac 1],
      ![-ell 0 - k * g 0 / (t * s),
        t - T 0 0 / s, -T 0 1 / s],
      ![-ell 1 - k * g 1 / (t * s),
        -T 1 0 / s, t - T 1 1 / s]]
  let theta : ℝ := t * s
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![theta - k * p, -ac 0, -ac 1],
      ![-(theta * ell 0 + k * g 0), theta - T 0 0, -T 0 1],
      ![-(theta * ell 1 + k * g 1), -T 1 0, theta - T 1 1]]
  have hAinv : Ainv * A = 1 := by
    ext (i | i) (j | j)
    · fin_cases i
      fin_cases j
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Ainv, A, ht0]
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Ainv, A]
    · fin_cases j
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Ainv, A, ht0, hs]
      field_simp
      ring
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      by_cases hij : i = j
      · subst j
        simp [Ainv, A, hs]
      · simp [Ainv, A, hij, hs]
  letI : Invertible A := invertibleOfLeftInverse A Ainv hAinv
  have hinv : ⅟A = Ainv := invOf_eq_left_inv hAinv
  have hscalar :
      Matrix.scalar ((Fin 1 ⊕ ι) ⊕ Fin 3) t =
        Matrix.fromBlocks (Matrix.scalar (Fin 1 ⊕ ι) t) 0 0
          (Matrix.scalar (Fin 3) t) := by
    ext (i | i) (j | j) <;>
      simp [Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  have hA : Matrix.scalar (Fin 1 ⊕ ι) t +
      -spectralGenericJ11 q = A := by
    ext (i | i) (j | j)
    · fin_cases i
      fin_cases j
      simp [A, spectralGenericJ11, Matrix.scalar_apply]
    · fin_cases i
      simp [A, spectralGenericJ11, Matrix.scalar_apply]
    · fin_cases j
      simp [A, spectralGenericJ11, Matrix.scalar_apply]
    · by_cases hij : i = j
      · subst j
        simp [A, spectralGenericJ11, Matrix.scalar_apply, s,
          sub_eq_add_neg]
      · simp [A, spectralGenericJ11, Matrix.scalar_apply, s, hij,
          sub_eq_add_neg]
  have hD0 : Matrix.scalar (Fin 3) t +
      -spectralGenericJ22 ac ell = D0 := by
    simp [D0, sub_eq_add_neg]
  have hblocks :
      Matrix.scalar ((Fin 1 ⊕ ι) ⊕ Fin 3) t -
          spectralGenericBlockJacobian k p q ac W ell D =
        Matrix.fromBlocks A B Cb D0 := by
    rw [hscalar, spectralGenericBlockJacobian, sub_eq_add_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    rw [hA, hD0]
    simp [B, Cb]
  have hAdet : A.det = t * s ^ Fintype.card ι := by
    let Cq : Matrix ι (Fin 1) ℝ := fun i _ ↦ -q i
    have hAblock : A = Matrix.fromBlocks (Matrix.scalar (Fin 1) t) 0
        Cq (Matrix.scalar ι s) := by
      ext (i | i) (j | j)
      · fin_cases i
        fin_cases j
        dsimp only [A]
        rw [Matrix.fromBlocks_apply₁₁]
        simp [A, Matrix.scalar_apply]
      · fin_cases i
        dsimp only [A]
        rw [Matrix.fromBlocks_apply₁₂]
        simp [A, Cq]
      · fin_cases j
        dsimp only [A]
        rw [Matrix.fromBlocks_apply₂₁]
      · dsimp only [A]
        rw [Matrix.fromBlocks_apply₂₂]
        by_cases hij : i = j
        · subst j
          simp [Matrix.scalar_apply]
        · simp [Matrix.scalar_apply, hij]
    rw [hAblock]
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp [Matrix.scalar, Matrix.det_diagonal]
  let K : Matrix (Fin 1 ⊕ ι) (Fin 3) ℝ :=
    fun i j ↦ match i with
      | Sum.inl _ => ![-k / t, 0, 0] j
      | Sum.inr i =>
          ![-q i * k / (t * s), -W i 0 / s, -W i 1 / s] j
  have hAinvB : Ainv * B = K := by
    ext (i | i) j
    · fin_cases i
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      fin_cases j <;>
        simp [Ainv, B, K, spectralGenericJ12, ht0] <;> ring_nf
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      fin_cases j <;>
        simp [Ainv, B, K, spectralGenericJ12, hs] <;>
        field_simp [ht0, hs] <;> ring
  let CK : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![p * k / t, 0, 0],
      ![k * g 0 / (t * s), T 0 0 / s, T 0 1 / s],
      ![k * g 1 / (t * s), T 1 0 / s, T 1 1 / s]]
  have hCbK : Cb * K = CK := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    fin_cases i
    · fin_cases j <;>
        simp [Cb, K, CK, spectralGenericJ21] <;> ring
    · fin_cases j
      · simpa [Cb, K, CK, spectralGenericJ21, g] using
          (sum_neg_mul_neg_mul_div
            (a := D 0) (b := q) (c := k) (d := t * s))
      · simpa [Cb, K, CK, spectralGenericJ21, T] using
          (sum_neg_mul_neg_div
            (a := D 0) (b := fun x ↦ W x 0) (d := s))
      · simpa [Cb, K, CK, spectralGenericJ21, T] using
          (sum_neg_mul_neg_div
            (a := D 0) (b := fun x ↦ W x 1) (d := s))
    · fin_cases j
      · simpa [Cb, K, CK, spectralGenericJ21, g] using
          (sum_neg_mul_neg_mul_div
            (a := D 1) (b := q) (c := k) (d := t * s))
      · simpa [Cb, K, CK, spectralGenericJ21, T] using
          (sum_neg_mul_neg_div
            (a := D 1) (b := fun x ↦ W x 0) (d := s))
      · simpa [Cb, K, CK, spectralGenericJ21, T] using
          (sum_neg_mul_neg_div
            (a := D 1) (b := fun x ↦ W x 1) (d := s))
  have hschur : D0 - Cb * Ainv * B = S := by
    rw [Matrix.mul_assoc, hAinvB, hCbK]
    ext i j
    dsimp only [D0]
    rw [Matrix.sub_apply, Matrix.sub_apply]
    fin_cases i <;> fin_cases j <;>
      simp [S, D0, CK, spectralGenericJ22,
        Matrix.scalar_apply, s] <;> ring
  let H : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![theta - (k * p + ac 0 * ell 0 + ac 1 * ell 1), -ac 0, -ac 1],
      ![-(k * g 0 + T 0 0 * ell 0 + T 0 1 * ell 1),
        theta - T 0 0, -T 0 1],
      ![-(k * g 1 + T 1 0 * ell 0 + T 1 1 * ell 1),
        -T 1 0, theta - T 1 1]]
  have hH : Matrix.scalar (Fin 3) theta -
        spectralGenericCriticalThetaMatrix
          k p q ac W ell D = H := by
    ext i j
    rw [Matrix.sub_apply]
    fin_cases i <;> fin_cases j <;>
      simp [H, spectralGenericCriticalThetaMatrix,
        Matrix.scalar_apply, g, T] <;> ring
  have hG_theta : G.det =
      (Matrix.scalar (Fin 3) theta -
        spectralGenericCriticalThetaMatrix
          k p q ac W ell D).det := by
    rw [hH, Matrix.det_fin_three G, Matrix.det_fin_three H]
    simp [G, H]
    ring
  have hG_S : G.det = t * s ^ 2 * S.det := by
    rw [Matrix.det_fin_three G, Matrix.det_fin_three S]
    simp [G, S, theta]
    field_simp [ht0, hs]
    ring
  change Polynomial.eval t
      (spectralGenericBlockJacobian k p q ac W ell D).charpoly =
    Polynomial.eval t
      (spectralGenericExpectedCharpoly k p q ac W ell D)
  rw [Matrix.eval_charpoly, hblocks, Matrix.det_fromBlocks₁₁, hinv,
    hschur, hAdet]
  have hpow : s ^ Fintype.card ι =
      s ^ (Fintype.card ι - 2) * s ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hcard]
  rw [hpow]
  calc
    t * (s ^ (Fintype.card ι - 2) * s ^ 2) * S.det =
        s ^ (Fintype.card ι - 2) * (t * s ^ 2 * S.det) := by ring
    _ = s ^ (Fintype.card ι - 2) * G.det := by rw [← hG_S]
    _ = s ^ (Fintype.card ι - 2) *
        (Matrix.scalar (Fin 3) theta -
          spectralGenericCriticalThetaMatrix
            k p q ac W ell D).det := by rw [hG_theta]
    _ = Polynomial.eval t
        (spectralGenericExpectedCharpoly k p q ac W ell D) := by
      simp [spectralGenericExpectedCharpoly, Polynomial.eval_comp,
        Matrix.eval_charpoly, s, theta]

end

end ProofProject
