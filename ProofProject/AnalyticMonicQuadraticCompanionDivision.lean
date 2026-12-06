module

public import ProofProject.AnalyticFiniteCoordinateFreeAlgebraLift
public import ProofProject.AnalyticImplicitFunction

@[expose] public section


/-!
# Companion-matrix analytic division by a monic quadratic

This file develops the finite-dimensional functional-calculus construction
needed for analytic division in one distinguished coordinate.  The
noncommutative analytic lift has an explicit positive convergence radius;
all matrix identities below are finite algebra.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 10000000

abbrev RealEnd (n : ℕ) :=
  (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)

/-- A real matrix as a continuous endomorphism of its finite-dimensional
coordinate space. -/
def matrixEnd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : RealEnd n :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' M)

/-- The matrix/continuous-endomorphism equivalence in finite dimension. -/
noncomputable def matrixEndEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] RealEnd n :=
  ((Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ]
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

@[simp]
theorem matrixEndEquiv_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixEndEquiv n M = matrixEnd M := rfl

/-- The matrix of a continuous endomorphism in the standard coordinate
basis. -/
def endMatrix {n : ℕ} (T : RealEnd n) : Matrix (Fin n) (Fin n) ℝ :=
  (matrixEndEquiv n).symm T

@[simp]
theorem matrixEnd_endMatrix {n : ℕ} (T : RealEnd n) :
    matrixEnd (endMatrix T) = T := by
  exact (matrixEndEquiv n).apply_symm_apply T

@[simp]
theorem endMatrix_matrixEnd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    endMatrix (matrixEnd M) = M := by
  exact (matrixEndEquiv n).symm_apply_apply M

@[simp]
theorem matrixEnd_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    matrixEnd M x = M.mulVec x := rfl

@[simp]
theorem matrixEnd_zero {n : ℕ} : matrixEnd (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext x i
  simp [matrixEnd]

@[simp]
theorem matrixEnd_one {n : ℕ} : matrixEnd (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext x i
  simp [matrixEnd]

@[simp]
theorem matrixEnd_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    matrixEnd (M + N) = matrixEnd M + matrixEnd N := by
  ext x i
  simp [matrixEnd, Matrix.add_mulVec]

@[simp]
theorem matrixEnd_smul {n : ℕ} (r : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixEnd (r • M) = r • matrixEnd M := by
  ext x i
  simp [matrixEnd, Matrix.smul_mulVec]

@[simp]
theorem matrixEnd_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    matrixEnd (M * N) = matrixEnd M * matrixEnd N := by
  ext x i
  simp [matrixEnd, ContinuousLinearMap.mul_apply, Matrix.mulVec_mulVec]

@[simp]
theorem matrixEnd_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    matrixEnd (M ^ k) = matrixEnd M ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

/-- A split `2 × 2` companion matrix for `X² - aX + e*h`.
Unlike the usual companion matrix, it tends to zero when all three
coefficients do. -/
def monicQuadraticCompanion (a e h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -e; h, a]

/-- The `3 × 3` upper-triangular divided-difference extension of the
companion matrix, with scalar point `b` in the first diagonal block. -/
def monicQuadraticDividedDifferenceMatrix (a e h b δ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![b, 0, δ; 0, 0, -e; 0, h, a]

@[simp]
theorem monicQuadraticCompanion_sq (a e h : ℝ) :
    monicQuadraticCompanion a e h ^ 2 =
      a • monicQuadraticCompanion a e h -
        (e * h) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, monicQuadraticCompanion, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- Entrywise block relation which packages the companion divided
difference identity.  The last two fields say

`s * [1,b] - [1,b] * A = (b²-a*b+e) * (top-right row of X)`.

Writing every entry explicitly keeps the subsequent multiplication proof
finite and independent of any matrix norm. -/
structure IsMonicQuadraticDividedDifference
    (a e h b δ s : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  topLeft : X 0 0 = s
  lowerLeft0 : X 1 0 = 0
  lowerLeft1 : X 2 0 = 0
  block00 : X 1 1 = A 0 0
  block01 : X 1 2 = A 0 1
  block10 : X 2 1 = A 1 0
  block11 : X 2 2 = A 1 1
  divided0 : δ * (s * h - (h * A 0 0 + b * A 1 0)) =
    (b ^ 2 - a * b + e * h) * X 0 1
  divided1 : δ * (s * b - (h * A 0 1 + b * A 1 1)) =
    (b ^ 2 - a * b + e * h) * X 0 2

theorem isMonicQuadraticDividedDifference_scalar (a e h b δ r : ℝ) :
    IsMonicQuadraticDividedDifference a e h b δ r
      (r • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  constructor <;> simp [mul_comm]

theorem isMonicQuadraticDividedDifference_generator (a e h b δ : ℝ) :
    IsMonicQuadraticDividedDifference a e h b δ b
      (monicQuadraticDividedDifferenceMatrix a e h b δ)
      (monicQuadraticCompanion a e h) := by
  constructor <;>
    simp [monicQuadraticDividedDifferenceMatrix,
      monicQuadraticCompanion] <;> ring <;> aesop

theorem IsMonicQuadraticDividedDifference.smul
    {a e h b δ s : ℝ} {X : Matrix (Fin 3) (Fin 3) ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hrel : IsMonicQuadraticDividedDifference a e h b δ s X A) (r : ℝ) :
    IsMonicQuadraticDividedDifference a e h b δ (r * s) (r • X) (r • A) := by
  rcases hrel with ⟨h00, h10, h20, h11, h12, h21, h22, hd0, hd1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change r * X 0 0 = r * s
    rw [h00]
  · change r * X 1 0 = 0
    rw [h10, mul_zero]
  · change r * X 2 0 = 0
    rw [h20, mul_zero]
  · change r * X 1 1 = r * A 0 0
    rw [h11]
  · change r * X 1 2 = r * A 0 1
    rw [h12]
  · change r * X 2 1 = r * A 1 0
    rw [h21]
  · change r * X 2 2 = r * A 1 1
    rw [h22]
  · change δ * (r * s * h - (h * (r * A 0 0) + b * (r * A 1 0))) =
      (b ^ 2 - a * b + e * h) * (r * X 0 1)
    linear_combination r * hd0
  · change δ * (r * s * b - (h * (r * A 0 1) + b * (r * A 1 1))) =
      (b ^ 2 - a * b + e * h) * (r * X 0 2)
    linear_combination r * hd1

theorem IsMonicQuadraticDividedDifference.add
    {a e h b δ s t : ℝ} {X Y : Matrix (Fin 3) (Fin 3) ℝ}
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : IsMonicQuadraticDividedDifference a e h b δ s X A)
    (hY : IsMonicQuadraticDividedDifference a e h b δ t Y B) :
    IsMonicQuadraticDividedDifference a e h b δ (s + t) (X + Y) (A + B) := by
  rcases hX with ⟨hX00, hX10, hX20, hX11, hX12, hX21, hX22, hXd0, hXd1⟩
  rcases hY with ⟨hY00, hY10, hY20, hY11, hY12, hY21, hY22, hYd0, hYd1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change X 0 0 + Y 0 0 = s + t
    rw [hX00, hY00]
  · change X 1 0 + Y 1 0 = 0
    rw [hX10, hY10, zero_add]
  · change X 2 0 + Y 2 0 = 0
    rw [hX20, hY20, zero_add]
  · change X 1 1 + Y 1 1 = A 0 0 + B 0 0
    rw [hX11, hY11]
  · change X 1 2 + Y 1 2 = A 0 1 + B 0 1
    rw [hX12, hY12]
  · change X 2 1 + Y 2 1 = A 1 0 + B 1 0
    rw [hX21, hY21]
  · change X 2 2 + Y 2 2 = A 1 1 + B 1 1
    rw [hX22, hY22]
  · change δ * ((s + t) * h -
        (h * (A 0 0 + B 0 0) + b * (A 1 0 + B 1 0))) =
      (b ^ 2 - a * b + e * h) * (X 0 1 + Y 0 1)
    linear_combination hXd0 + hYd0
  · change δ * ((s + t) * b -
        (h * (A 0 1 + B 0 1) + b * (A 1 1 + B 1 1))) =
      (b ^ 2 - a * b + e * h) * (X 0 2 + Y 0 2)
    linear_combination hXd1 + hYd1

theorem IsMonicQuadraticDividedDifference.mul
    {a e h b δ s t : ℝ} {X Y : Matrix (Fin 3) (Fin 3) ℝ}
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : IsMonicQuadraticDividedDifference a e h b δ s X A)
    (hY : IsMonicQuadraticDividedDifference a e h b δ t Y B) :
    IsMonicQuadraticDividedDifference a e h b δ (s * t) (X * Y) (A * B) := by
  rcases hX with ⟨hX00, hX10, hX20, hX11, hX12, hX21, hX22, hXd0, hXd1⟩
  rcases hY with ⟨hY00, hY10, hY20, hY11, hY12, hY21, hY22, hYd0, hYd1⟩
  constructor <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;>
    simp only [hX00, hX10, hX20, hX11, hX12, hX21, hX22,
      hY00, hY10, hY20, hY11, hY12, hY21, hY22,
      zero_mul, mul_zero, zero_add, add_zero] <;>
    try ring <;>
    try {linear_combination s * hYd0 + hXd0 * (B 0 0) +
      hXd1 * (B 1 0)} <;>
    try {linear_combination s * hYd1 + hXd0 * (B 0 1) +
      hXd1 * (B 1 1)}

/-- Matrix inputs for evaluating an analytic germ on the companion block.
The fourth scalar coordinate is distinguished. -/
def monicQuadraticCompanionInput
    (x : Fin 4 → ℝ) (a e h : ℝ) (i : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if i = 3 then monicQuadraticCompanion a e h else x i • 1

/-- Matrix inputs for the corresponding divided-difference block. -/
def monicQuadraticDividedDifferenceInput
    (x : Fin 4 → ℝ) (a e h δ : ℝ) (i : Fin 4) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if i = 3 then
    monicQuadraticDividedDifferenceMatrix a e h (x 3) δ
  else x i • 1

theorem isMonicQuadraticDividedDifference_input
    (x : Fin 4 → ℝ) (a e h δ : ℝ) (i : Fin 4) :
    IsMonicQuadraticDividedDifference a e h (x 3) δ (x i)
      (monicQuadraticDividedDifferenceInput x a e h δ i)
      (monicQuadraticCompanionInput x a e h i) := by
  by_cases hi : i = 3
  · subst i
    simpa [monicQuadraticCompanionInput,
      monicQuadraticDividedDifferenceInput] using
        isMonicQuadraticDividedDifference_generator a e h (x 3) δ
  · simpa [monicQuadraticCompanionInput,
      monicQuadraticDividedDifferenceInput, hi] using
        isMonicQuadraticDividedDifference_scalar a e h (x 3) δ (x i)

theorem IsMonicQuadraticDividedDifference.list_prod
    (x : Fin 4 → ℝ) (a e h δ : ℝ) (w : List (Fin 4)) :
    IsMonicQuadraticDividedDifference a e h (x 3) δ
      (w.map x).prod
      (w.map (monicQuadraticDividedDifferenceInput x a e h δ)).prod
      (w.map (monicQuadraticCompanionInput x a e h)).prod := by
  induction w with
  | nil =>
      simpa using isMonicQuadraticDividedDifference_scalar a e h (x 3) δ 1
  | cons i w ih =>
      simpa only [List.map_cons, List.prod_cons] using
        (isMonicQuadraticDividedDifference_input x a e h δ i).mul ih

theorem matrixEnd_list_prod {n : ℕ}
    (L : List (Matrix (Fin n) (Fin n) ℝ)) :
    matrixEnd L.prod = (L.map matrixEnd).prod := by
  induction L with
  | nil => simp
  | cons M L ih => simp only [List.prod_cons, List.map_cons, matrixEnd_mul, ih]

theorem list_prod_ofFn_eq_fin_prod {R : Type*} [CommMonoid R]
    {n : ℕ} (f : Fin n → R) :
    (List.ofFn f).prod = ∏ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      exact congrArg (f 0 * ·) (ih (fun i ↦ f i.succ))

theorem matrixEnd_finset_sum {n : ℕ} {κ : Type*} [Fintype κ]
    (F : κ → Matrix (Fin n) (Fin n) ℝ) :
    matrixEnd (∑ i, F i) = ∑ i, matrixEnd (F i) := by
  classical
  ext x j
  simp [matrixEnd, Matrix.mulVec, Finset.sum_mul]

/-- The finite matrix polynomial underlying one coefficient of the free
analytic lift. -/
def freeLiftCoeffMatrix {n : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ)
    (k : ℕ) (Z : Fin 4 → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ w : Fin k → Fin 4,
    (p k (fun j ↦ Pi.single (w j) 1)) •
      (List.ofFn (fun j ↦ Z (w j))).prod

theorem freeLiftCoeff_matrixEnd {n : ℕ} [NeZero n]
    (p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ)
    (k : ℕ) (Z : Fin 4 → Matrix (Fin n) (Fin n) ℝ) :
    freeLiftCoeff (A := RealEnd n) p k
        (fun _ ↦ fun i ↦ matrixEnd (Z i)) =
      matrixEnd (freeLiftCoeffMatrix p k Z) := by
  classical
  simp only [freeLiftCoeff, ContinuousMultilinearMap.sum_apply,
    freeLiftCoeffMatrix]
  rw [matrixEnd_finset_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [freeLiftSummand_apply]
  have hlist :
      List.ofFn (fun j : Fin k ↦ matrixEnd (Z (w j))) =
        (List.ofFn (fun j : Fin k ↦ Z (w j))).map matrixEnd := by
    exact List.ofFn_comp' (fun j : Fin k ↦ Z (w j)) matrixEnd
  rw [hlist, ← matrixEnd_list_prod, ← matrixEnd_smul]

theorem isMonicQuadraticDividedDifference_freeLiftCoeffMatrix
    (p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ)
    (k : ℕ) (x : Fin 4 → ℝ) (a e h δ : ℝ) :
    IsMonicQuadraticDividedDifference a e h (x 3) δ
      (p k (fun _ ↦ x))
      (freeLiftCoeffMatrix p k
        (monicQuadraticDividedDifferenceInput x a e h δ))
      (freeLiftCoeffMatrix p k
        (monicQuadraticCompanionInput x a e h)) := by
  classical
  rw [multilinear_diagonal_eq_sum_words p k x]
  simp only [freeLiftCoeffMatrix, List.prod_ofFn]
  let words : Finset (Fin k → Fin 4) := Finset.univ
  change IsMonicQuadraticDividedDifference a e h (x 3) δ
    (∑ w ∈ words,
      (∏ j, x (w j)) * p k (fun j ↦ Pi.single (w j) 1))
    (∑ w ∈ words,
      (p k (fun j ↦ Pi.single (w j) 1)) •
        (List.ofFn (fun j ↦
          monicQuadraticDividedDifferenceInput x a e h δ (w j))).prod)
    (∑ w ∈ words,
      (p k (fun j ↦ Pi.single (w j) 1)) •
        (List.ofFn (fun j ↦
          monicQuadraticCompanionInput x a e h (w j))).prod)
  induction words using Finset.induction_on with
  | empty =>
      simp
      simpa using isMonicQuadraticDividedDifference_scalar a e h (x 3) δ 0
  | @insert w words hw ih =>
      simp only [Finset.mem_univ, Finset.sum_insert, hw, not_false_eq_true]
      have hword := IsMonicQuadraticDividedDifference.list_prod x a e h δ
        (List.ofFn w)
      have hscaled := hword.smul
        (p k (fun j ↦ Pi.single (w j) 1))
      have hprod : ((List.ofFn w).map x).prod = ∏ j, x (w j) := by
        rw [← List.ofFn_comp']
        exact list_prod_ofFn_eq_fin_prod (fun j ↦ x (w j))
      have hDD :
          (List.ofFn w).map
              (monicQuadraticDividedDifferenceInput x a e h δ) =
            List.ofFn (fun j ↦
              monicQuadraticDividedDifferenceInput x a e h δ (w j)) := by
        exact (List.ofFn_comp' w
          (monicQuadraticDividedDifferenceInput x a e h δ)).symm
      have hC :
          (List.ofFn w).map (monicQuadraticCompanionInput x a e h) =
            List.ofFn (fun j ↦
              monicQuadraticCompanionInput x a e h (w j)) := by
        exact (List.ofFn_comp' w
          (monicQuadraticCompanionInput x a e h)).symm
      rw [hprod, hDD, hC] at hscaled
      convert hscaled.add ih using 1 <;> ring

/-- Evaluation of one matrix entry as a continuous linear map. -/
def matrixEntryCLM {n : ℕ} (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin n ↦ Fin n → ℝ) i)

@[simp]
theorem matrixEntryCLM_apply {n : ℕ} (i j : Fin n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixEntryCLM i j M = M i j := rfl

theorem HasSum.matrix_entry {n : ℕ} {κ : Type*}
    {F : κ → Matrix (Fin n) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hF : HasSum F M) (i j : Fin n) :
    HasSum (fun k ↦ F k i j) (M i j) := by
  have hm := hF.map (matrixEntryCLM i j) (matrixEntryCLM i j).continuous
  apply HasSum.congr_fun hm
  intro k
  exact matrixEntryCLM_apply i j (F k)

/-- The coefficientwise companion relation is closed under convergent
sums.  This is the exact limit step needed to pass from finite polynomial
division to an analytic germ. -/
theorem IsMonicQuadraticDividedDifference.hasSum
    {a e h b δ : ℝ} {s : ℕ → ℝ} {S : ℝ}
    {X : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    {Xsum : Matrix (Fin 3) (Fin 3) ℝ}
    {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {Asum : Matrix (Fin 2) (Fin 2) ℝ}
    (hrel : ∀ n, IsMonicQuadraticDividedDifference a e h b δ
      (s n) (X n) (A n))
    (hs : HasSum s S) (hX : HasSum X Xsum) (hA : HasSum A Asum) :
    IsMonicQuadraticDividedDifference a e h b δ S Xsum Asum := by
  have hsMulH := hs.mul_right h
  have hsMulB := hs.mul_right b
  have hA00 := HasSum.matrix_entry hA 0 0
  have hA01 := HasSum.matrix_entry hA 0 1
  have hA10 := HasSum.matrix_entry hA 1 0
  have hA11 := HasSum.matrix_entry hA 1 1
  have hX00 := HasSum.matrix_entry hX 0 0
  have hX10 := HasSum.matrix_entry hX 1 0
  have hX20 := HasSum.matrix_entry hX 2 0
  have hX11 := HasSum.matrix_entry hX 1 1
  have hX12 := HasSum.matrix_entry hX 1 2
  have hX21 := HasSum.matrix_entry hX 2 1
  have hX22 := HasSum.matrix_entry hX 2 2
  have hX01 := HasSum.matrix_entry hX 0 1
  have hX02 := HasSum.matrix_entry hX 0 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hs' : HasSum (fun n ↦ X n 0 0) S :=
      hs.congr_fun fun n ↦ (hrel n).topLeft
    exact hX00.unique hs'
  · have hz : HasSum (fun _n : ℕ ↦ (0 : ℝ)) 0 := hasSum_zero
    have hz' : HasSum (fun n ↦ X n 1 0) 0 :=
      hz.congr_fun fun n ↦ (hrel n).lowerLeft0
    exact hX10.unique hz'
  · have hz : HasSum (fun _n : ℕ ↦ (0 : ℝ)) 0 := hasSum_zero
    have hz' : HasSum (fun n ↦ X n 2 0) 0 :=
      hz.congr_fun fun n ↦ (hrel n).lowerLeft1
    exact hX20.unique hz'
  · have h' : HasSum (fun n ↦ X n 1 1) (Asum 0 0) :=
      hA00.congr_fun fun n ↦ (hrel n).block00
    exact hX11.unique h'
  · have h' : HasSum (fun n ↦ X n 1 2) (Asum 0 1) :=
      hA01.congr_fun fun n ↦ (hrel n).block01
    exact hX12.unique h'
  · have h' : HasSum (fun n ↦ X n 2 1) (Asum 1 0) :=
      hA10.congr_fun fun n ↦ (hrel n).block10
    exact hX21.unique h'
  · have h' : HasSum (fun n ↦ X n 2 2) (Asum 1 1) :=
      hA11.congr_fun fun n ↦ (hrel n).block11
    exact hX22.unique h'
  · have hleft : HasSum
        (fun n ↦ δ * (s n * h - (h * A n 0 0 + b * A n 1 0)))
        (δ * (S * h - (h * Asum 0 0 + b * Asum 1 0))) := by
      simpa only [smul_eq_mul] using
        (hsMulH.sub
          ((hA00.mul_left h).add (hA10.mul_left b))).const_smul δ
    have hright : HasSum
        (fun n ↦ (b ^ 2 - a * b + e * h) * X n 0 1)
        ((b ^ 2 - a * b + e * h) * Xsum 0 1) :=
      hX01.mul_left _
    exact hleft.unique (hright.congr_fun fun n ↦ (hrel n).divided0)
  · have hleft : HasSum
        (fun n ↦ δ * (s n * b - (h * A n 0 1 + b * A n 1 1)))
        (δ * (S * b - (h * Asum 0 1 + b * Asum 1 1))) := by
      simpa only [smul_eq_mul] using
        (hsMulB.sub
          ((hA01.mul_left h).add (hA11.mul_left b))).const_smul δ
    have hright : HasSum
        (fun n ↦ (b ^ 2 - a * b + e * h) * X n 0 2)
        ((b ^ 2 - a * b + e * h) * Xsum 0 2) :=
      hX02.mul_left _
    exact hleft.unique (hright.congr_fun fun n ↦ (hrel n).divided1)

def monicQuadraticCompanionEndInput
    (x : Fin 4 → ℝ) (a e h : ℝ) : Fin 4 → RealEnd 2 :=
  fun i ↦ matrixEnd (monicQuadraticCompanionInput x a e h i)

def monicQuadraticDividedDifferenceEndInput
    (x : Fin 4 → ℝ) (a e h δ : ℝ) : Fin 4 → RealEnd 3 :=
  fun i ↦ matrixEnd (monicQuadraticDividedDifferenceInput x a e h δ i)

/-- Summed analytic companion identity at every point where the three
relevant power series converge. -/
theorem isMonicQuadraticDividedDifference_freeLift_sum
    {f : (Fin 4 → ℝ) → ℝ}
    {p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ}
    (x : Fin 4 → ℝ) (a e h δ : ℝ)
    (hs : HasSum (fun n ↦ p n (fun _ ↦ x)) (f x))
    (hcomp : monicQuadraticCompanionEndInput x a e h ∈
      Metric.eball 0 (freeLift (A := RealEnd 2) p).radius)
    (hdiv : monicQuadraticDividedDifferenceEndInput x a e h δ ∈
      Metric.eball 0 (freeLift (A := RealEnd 3) p).radius) :
    IsMonicQuadraticDividedDifference a e h (x 3) δ (f x)
      (endMatrix ((freeLift (A := RealEnd 3) p).sum
        (monicQuadraticDividedDifferenceEndInput x a e h δ)))
      (endMatrix ((freeLift (A := RealEnd 2) p).sum
        (monicQuadraticCompanionEndInput x a e h))) := by
  have hEnd2 := (freeLift (A := RealEnd 2) p).hasSum hcomp
  have hEnd3 := (freeLift (A := RealEnd 3) p).hasSum hdiv
  have hMat2Raw := hEnd2.map (matrixEndEquiv 2).symm
    (matrixEndEquiv 2).symm.continuous
  have hMat3Raw := hEnd3.map (matrixEndEquiv 3).symm
    (matrixEndEquiv 3).symm.continuous
  have hMat2 : HasSum
      (fun n ↦ freeLiftCoeffMatrix p n
        (monicQuadraticCompanionInput x a e h))
      (endMatrix ((freeLift (A := RealEnd 2) p).sum
        (monicQuadraticCompanionEndInput x a e h))) := by
    apply HasSum.congr_fun hMat2Raw
    intro n
    change freeLiftCoeffMatrix p n
        (monicQuadraticCompanionInput x a e h) =
      (matrixEndEquiv 2).symm
        (freeLiftCoeff (A := RealEnd 2) p n
          (fun _ ↦ monicQuadraticCompanionEndInput x a e h))
    rw [show monicQuadraticCompanionEndInput x a e h =
        fun i ↦ matrixEnd (monicQuadraticCompanionInput x a e h i) by rfl]
    rw [freeLiftCoeff_matrixEnd]
    exact (matrixEndEquiv 2).symm_apply_apply _ |>.symm
  have hMat3 : HasSum
      (fun n ↦ freeLiftCoeffMatrix p n
        (monicQuadraticDividedDifferenceInput x a e h δ))
      (endMatrix ((freeLift (A := RealEnd 3) p).sum
        (monicQuadraticDividedDifferenceEndInput x a e h δ))) := by
    apply HasSum.congr_fun hMat3Raw
    intro n
    change freeLiftCoeffMatrix p n
        (monicQuadraticDividedDifferenceInput x a e h δ) =
      (matrixEndEquiv 3).symm
        (freeLiftCoeff (A := RealEnd 3) p n
          (fun _ ↦ monicQuadraticDividedDifferenceEndInput x a e h δ))
    rw [show monicQuadraticDividedDifferenceEndInput x a e h δ =
        fun i ↦ matrixEnd
          (monicQuadraticDividedDifferenceInput x a e h δ i) by rfl]
    rw [freeLiftCoeff_matrixEnd]
    exact (matrixEndEquiv 3).symm_apply_apply _ |>.symm
  exact IsMonicQuadraticDividedDifference.hasSum
    (fun n ↦ isMonicQuadraticDividedDifference_freeLiftCoeffMatrix
      p n x a e h δ) hs hMat3 hMat2

end


end ProofProject
