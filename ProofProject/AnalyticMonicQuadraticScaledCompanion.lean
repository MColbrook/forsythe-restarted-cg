module

public import ProofProject.AnalyticMonicQuadraticCompanionDivision

@[expose] public section


/-!
# A small scaled companion giving monic-quadratic division

The split companion in `AnalyticMonicQuadraticCompanionDivision` is useful
for convergence, but its natural cyclic row starts with a vanishing
coefficient and therefore only divides a multiple of the scalar function.
Here a fixed nonzero scale `lambda` is put in the lower-left entry. The
companion can still be chosen arbitrarily close to zero, while the cyclic
row starts with `1`; consequently the first divided-difference identity is
the actual monic quadratic division formula.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 10000000

/-- Scaled standard companion for `X^2 - a*X + beta`. -/
def scaledMonicQuadraticCompanion (a beta lambda : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -beta / lambda; lambda, a]

/-- Upper-triangular divided-difference extension at the scalar point `b`. -/
def scaledMonicQuadraticDividedDifferenceMatrix
    (a beta b delta lambda : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![b, 0, delta; 0, 0, -beta / lambda; 0, lambda, a]

@[simp]
theorem scaledMonicQuadraticCompanion_sq
    (a beta lambda : ℝ) (hlambda : lambda ≠ 0) :
    scaledMonicQuadraticCompanion a beta lambda ^ 2 =
      a • scaledMonicQuadraticCompanion a beta lambda -
        beta • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, scaledMonicQuadraticCompanion, Matrix.mul_apply,
      Fin.sum_univ_two] <;> field_simp [hlambda] <;> ring

/-- The block relation for the scaled cyclic row `[1,b/lambda]`.
Its first divided field is exactly

`delta*lambda*(s - A00 - (b/lambda)*A10) =
  (b^2-a*b+beta)*X01`.

Thus nonzero `delta` and `lambda` give division of `s` itself, with affine
remainder `A00 + b*(A10/lambda)`. -/
structure IsScaledMonicQuadraticDividedDifference
    (a beta b delta lambda s : ℝ)
    (X : Matrix (Fin 3) (Fin 3) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  topLeft : X 0 0 = s
  lowerLeft0 : X 1 0 = 0
  lowerLeft1 : X 2 0 = 0
  block00 : X 1 1 = A 0 0
  block01 : X 1 2 = A 0 1
  block10 : X 2 1 = A 1 0
  block11 : X 2 2 = A 1 1
  divided0 : delta * lambda *
      (s - (A 0 0 + (b / lambda) * A 1 0)) =
    (b ^ 2 - a * b + beta) * X 0 1
  divided1 : delta * lambda *
      (s * (b / lambda) - (A 0 1 + (b / lambda) * A 1 1)) =
    (b ^ 2 - a * b + beta) * X 0 2

theorem isScaledMonicQuadraticDividedDifference_scalar
    (a beta b delta lambda r : ℝ) :
    IsScaledMonicQuadraticDividedDifference a beta b delta lambda r
      (r • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  constructor <;> simp [mul_comm]

theorem isScaledMonicQuadraticDividedDifference_generator
    (a beta b delta lambda : ℝ) (hlambda : lambda ≠ 0) :
    IsScaledMonicQuadraticDividedDifference a beta b delta lambda b
      (scaledMonicQuadraticDividedDifferenceMatrix
        a beta b delta lambda)
      (scaledMonicQuadraticCompanion a beta lambda) := by
  constructor <;>
    simp [scaledMonicQuadraticDividedDifferenceMatrix,
      scaledMonicQuadraticCompanion] <;>
    field_simp [hlambda] <;> ring <;> aesop

theorem IsScaledMonicQuadraticDividedDifference.smul
    {a beta b delta lambda s : ℝ}
    {X : Matrix (Fin 3) (Fin 3) ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hrel : IsScaledMonicQuadraticDividedDifference
      a beta b delta lambda s X A) (r : ℝ) :
    IsScaledMonicQuadraticDividedDifference
      a beta b delta lambda (r * s) (r • X) (r • A) := by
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
  · change delta * lambda *
        (r * s - (r * A 0 0 + (b / lambda) * (r * A 1 0))) =
      (b ^ 2 - a * b + beta) * (r * X 0 1)
    linear_combination r * hd0
  · change delta * lambda *
        (r * s * (b / lambda) -
          (r * A 0 1 + (b / lambda) * (r * A 1 1))) =
      (b ^ 2 - a * b + beta) * (r * X 0 2)
    linear_combination r * hd1

theorem IsScaledMonicQuadraticDividedDifference.add
    {a beta b delta lambda s t : ℝ}
    {X Y : Matrix (Fin 3) (Fin 3) ℝ}
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : IsScaledMonicQuadraticDividedDifference
      a beta b delta lambda s X A)
    (hY : IsScaledMonicQuadraticDividedDifference
      a beta b delta lambda t Y B) :
    IsScaledMonicQuadraticDividedDifference
      a beta b delta lambda (s + t) (X + Y) (A + B) := by
  rcases hX with ⟨hX00, hX10, hX20, hX11, hX12, hX21, hX22,
    hXd0, hXd1⟩
  rcases hY with ⟨hY00, hY10, hY20, hY11, hY12, hY21, hY22,
    hYd0, hYd1⟩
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
  · change delta * lambda *
        (s + t - ((A 0 0 + B 0 0) +
          (b / lambda) * (A 1 0 + B 1 0))) =
      (b ^ 2 - a * b + beta) * (X 0 1 + Y 0 1)
    linear_combination hXd0 + hYd0
  · change delta * lambda *
        ((s + t) * (b / lambda) - ((A 0 1 + B 0 1) +
          (b / lambda) * (A 1 1 + B 1 1))) =
      (b ^ 2 - a * b + beta) * (X 0 2 + Y 0 2)
    linear_combination hXd1 + hYd1

theorem IsScaledMonicQuadraticDividedDifference.mul
    {a beta b delta lambda s t : ℝ}
    {X Y : Matrix (Fin 3) (Fin 3) ℝ}
    {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : IsScaledMonicQuadraticDividedDifference
      a beta b delta lambda s X A)
    (hY : IsScaledMonicQuadraticDividedDifference
      a beta b delta lambda t Y B) :
    IsScaledMonicQuadraticDividedDifference
      a beta b delta lambda (s * t) (X * Y) (A * B) := by
  rcases hX with ⟨hX00, hX10, hX20, hX11, hX12, hX21, hX22,
    hXd0, hXd1⟩
  rcases hY with ⟨hY00, hY10, hY20, hY11, hY12, hY21, hY22,
    hYd0, hYd1⟩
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

def scaledMonicQuadraticCompanionInput
    (x : Fin 4 → ℝ) (a beta lambda : ℝ) (i : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if i = 3 then scaledMonicQuadraticCompanion a beta lambda
  else x i • 1

def scaledMonicQuadraticDividedDifferenceInput
    (x : Fin 4 → ℝ) (a beta delta lambda : ℝ) (i : Fin 4) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if i = 3 then
    scaledMonicQuadraticDividedDifferenceMatrix
      a beta (x 3) delta lambda
  else x i • 1

theorem isScaledMonicQuadraticDividedDifference_input
    (x : Fin 4 → ℝ) (a beta delta lambda : ℝ)
    (hlambda : lambda ≠ 0) (i : Fin 4) :
    IsScaledMonicQuadraticDividedDifference
      a beta (x 3) delta lambda (x i)
      (scaledMonicQuadraticDividedDifferenceInput
        x a beta delta lambda i)
      (scaledMonicQuadraticCompanionInput x a beta lambda i) := by
  by_cases hi : i = 3
  · subst i
    simpa [scaledMonicQuadraticCompanionInput,
      scaledMonicQuadraticDividedDifferenceInput] using
        isScaledMonicQuadraticDividedDifference_generator
          a beta (x 3) delta lambda hlambda
  · simpa [scaledMonicQuadraticCompanionInput,
      scaledMonicQuadraticDividedDifferenceInput, hi] using
        isScaledMonicQuadraticDividedDifference_scalar
          a beta (x 3) delta lambda (x i)

theorem IsScaledMonicQuadraticDividedDifference.list_prod
    (x : Fin 4 → ℝ) (a beta delta lambda : ℝ)
    (hlambda : lambda ≠ 0) (w : List (Fin 4)) :
    IsScaledMonicQuadraticDividedDifference
      a beta (x 3) delta lambda (w.map x).prod
      (w.map (scaledMonicQuadraticDividedDifferenceInput
        x a beta delta lambda)).prod
      (w.map (scaledMonicQuadraticCompanionInput
        x a beta lambda)).prod := by
  induction w with
  | nil =>
      simpa using isScaledMonicQuadraticDividedDifference_scalar
        a beta (x 3) delta lambda 1
  | cons i w ih =>
      simpa only [List.map_cons, List.prod_cons] using
        (isScaledMonicQuadraticDividedDifference_input
          x a beta delta lambda hlambda i).mul ih

theorem isScaledMonicQuadraticDividedDifference_freeLiftCoeffMatrix
    (p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ)
    (k : ℕ) (x : Fin 4 → ℝ) (a beta delta lambda : ℝ)
    (hlambda : lambda ≠ 0) :
    IsScaledMonicQuadraticDividedDifference
      a beta (x 3) delta lambda (p k (fun _ ↦ x))
      (freeLiftCoeffMatrix p k
        (scaledMonicQuadraticDividedDifferenceInput
          x a beta delta lambda))
      (freeLiftCoeffMatrix p k
        (scaledMonicQuadraticCompanionInput x a beta lambda)) := by
  classical
  rw [multilinear_diagonal_eq_sum_words p k x]
  simp only [freeLiftCoeffMatrix, List.prod_ofFn]
  let words : Finset (Fin k → Fin 4) := Finset.univ
  change IsScaledMonicQuadraticDividedDifference
    a beta (x 3) delta lambda
    (∑ w ∈ words,
      (∏ j, x (w j)) * p k (fun j ↦ Pi.single (w j) 1))
    (∑ w ∈ words,
      (p k (fun j ↦ Pi.single (w j) 1)) •
        (List.ofFn (fun j ↦
          scaledMonicQuadraticDividedDifferenceInput
            x a beta delta lambda (w j))).prod)
    (∑ w ∈ words,
      (p k (fun j ↦ Pi.single (w j) 1)) •
        (List.ofFn (fun j ↦
          scaledMonicQuadraticCompanionInput
            x a beta lambda (w j))).prod)
  induction words using Finset.induction_on with
  | empty =>
      simp
      simpa using isScaledMonicQuadraticDividedDifference_scalar
        a beta (x 3) delta lambda 0
  | @insert w words hw ih =>
      simp only [Finset.mem_univ, Finset.sum_insert, hw, not_false_eq_true]
      have hword := IsScaledMonicQuadraticDividedDifference.list_prod
        x a beta delta lambda hlambda (List.ofFn w)
      have hscaled := hword.smul
        (p k (fun j ↦ Pi.single (w j) 1))
      have hprod : ((List.ofFn w).map x).prod = ∏ j, x (w j) := by
        rw [← List.ofFn_comp']
        exact list_prod_ofFn_eq_fin_prod (fun j ↦ x (w j))
      have hDD :
          (List.ofFn w).map
              (scaledMonicQuadraticDividedDifferenceInput
                x a beta delta lambda) =
            List.ofFn (fun j ↦
              scaledMonicQuadraticDividedDifferenceInput
                x a beta delta lambda (w j)) := by
        exact (List.ofFn_comp' w
          (scaledMonicQuadraticDividedDifferenceInput
            x a beta delta lambda)).symm
      have hC :
          (List.ofFn w).map
              (scaledMonicQuadraticCompanionInput x a beta lambda) =
            List.ofFn (fun j ↦
              scaledMonicQuadraticCompanionInput
                x a beta lambda (w j)) := by
        exact (List.ofFn_comp' w
          (scaledMonicQuadraticCompanionInput
            x a beta lambda)).symm
      rw [hprod, hDD, hC] at hscaled
      convert hscaled.add ih using 1 <;> ring

theorem IsScaledMonicQuadraticDividedDifference.hasSum
    {a beta b delta lambda : ℝ} {s : ℕ → ℝ} {S : ℝ}
    {X : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    {Xsum : Matrix (Fin 3) (Fin 3) ℝ}
    {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {Asum : Matrix (Fin 2) (Fin 2) ℝ}
    (hrel : ∀ n, IsScaledMonicQuadraticDividedDifference
      a beta b delta lambda (s n) (X n) (A n))
    (hs : HasSum s S) (hX : HasSum X Xsum) (hA : HasSum A Asum) :
    IsScaledMonicQuadraticDividedDifference
      a beta b delta lambda S Xsum Asum := by
  have hsB := hs.mul_right (b / lambda)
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
  · exact hX00.unique
      (hs.congr_fun fun n ↦ (hrel n).topLeft)
  · exact hX10.unique
      (hasSum_zero.congr_fun fun n ↦ (hrel n).lowerLeft0)
  · exact hX20.unique
      (hasSum_zero.congr_fun fun n ↦ (hrel n).lowerLeft1)
  · exact hX11.unique
      (hA00.congr_fun fun n ↦ (hrel n).block00)
  · exact hX12.unique
      (hA01.congr_fun fun n ↦ (hrel n).block01)
  · exact hX21.unique
      (hA10.congr_fun fun n ↦ (hrel n).block10)
  · exact hX22.unique
      (hA11.congr_fun fun n ↦ (hrel n).block11)
  · have hleft : HasSum
        (fun n ↦ delta * lambda *
          (s n - (A n 0 0 + (b / lambda) * A n 1 0)))
        (delta * lambda *
          (S - (Asum 0 0 + (b / lambda) * Asum 1 0))) := by
      simpa only [smul_eq_mul] using
        (hs.sub (hA00.add (hA10.mul_left (b / lambda))))
          |>.const_smul (delta * lambda)
    have hright : HasSum
        (fun n ↦ (b ^ 2 - a * b + beta) * X n 0 1)
        ((b ^ 2 - a * b + beta) * Xsum 0 1) :=
      hX01.mul_left _
    exact hleft.unique
      (hright.congr_fun fun n ↦ (hrel n).divided0)
  · have hleft : HasSum
        (fun n ↦ delta * lambda *
          (s n * (b / lambda) -
            (A n 0 1 + (b / lambda) * A n 1 1)))
        (delta * lambda *
          (S * (b / lambda) -
            (Asum 0 1 + (b / lambda) * Asum 1 1))) := by
      simpa only [smul_eq_mul] using
        (hsB.sub (hA01.add (hA11.mul_left (b / lambda))))
          |>.const_smul (delta * lambda)
    have hright : HasSum
        (fun n ↦ (b ^ 2 - a * b + beta) * X n 0 2)
        ((b ^ 2 - a * b + beta) * Xsum 0 2) :=
      hX02.mul_left _
    exact hleft.unique
      (hright.congr_fun fun n ↦ (hrel n).divided1)

def scaledMonicQuadraticCompanionEndInput
    (x : Fin 4 → ℝ) (a beta lambda : ℝ) : Fin 4 → RealEnd 2 :=
  fun i ↦ matrixEnd
    (scaledMonicQuadraticCompanionInput x a beta lambda i)

def scaledMonicQuadraticDividedDifferenceEndInput
    (x : Fin 4 → ℝ) (a beta delta lambda : ℝ) : Fin 4 → RealEnd 3 :=
  fun i ↦ matrixEnd
    (scaledMonicQuadraticDividedDifferenceInput
      x a beta delta lambda i)

/-- Summed scaled companion identity wherever the scalar and two matrix
series converge. -/
theorem isScaledMonicQuadraticDividedDifference_freeLift_sum
    {f : (Fin 4 → ℝ) → ℝ}
    {p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ}
    (x : Fin 4 → ℝ) (a beta delta lambda : ℝ)
    (hlambda : lambda ≠ 0)
    (hs : HasSum (fun n ↦ p n (fun _ ↦ x)) (f x))
    (hcomp : scaledMonicQuadraticCompanionEndInput
        x a beta lambda ∈
      Metric.eball 0 (freeLift (A := RealEnd 2) p).radius)
    (hdiv : scaledMonicQuadraticDividedDifferenceEndInput
        x a beta delta lambda ∈
      Metric.eball 0 (freeLift (A := RealEnd 3) p).radius) :
    IsScaledMonicQuadraticDividedDifference
      a beta (x 3) delta lambda (f x)
      (endMatrix ((freeLift (A := RealEnd 3) p).sum
        (scaledMonicQuadraticDividedDifferenceEndInput
          x a beta delta lambda)))
      (endMatrix ((freeLift (A := RealEnd 2) p).sum
        (scaledMonicQuadraticCompanionEndInput
          x a beta lambda))) := by
  have hEnd2 := (freeLift (A := RealEnd 2) p).hasSum hcomp
  have hEnd3 := (freeLift (A := RealEnd 3) p).hasSum hdiv
  have hMat2Raw := hEnd2.map (matrixEndEquiv 2).symm
    (matrixEndEquiv 2).symm.continuous
  have hMat3Raw := hEnd3.map (matrixEndEquiv 3).symm
    (matrixEndEquiv 3).symm.continuous
  have hMat2 : HasSum
      (fun n ↦ freeLiftCoeffMatrix p n
        (scaledMonicQuadraticCompanionInput x a beta lambda))
      (endMatrix ((freeLift (A := RealEnd 2) p).sum
        (scaledMonicQuadraticCompanionEndInput
          x a beta lambda))) := by
    apply HasSum.congr_fun hMat2Raw
    intro n
    change freeLiftCoeffMatrix p n
        (scaledMonicQuadraticCompanionInput x a beta lambda) =
      (matrixEndEquiv 2).symm
        (freeLiftCoeff (A := RealEnd 2) p n
          (fun _ ↦ scaledMonicQuadraticCompanionEndInput
            x a beta lambda))
    rw [show scaledMonicQuadraticCompanionEndInput x a beta lambda =
        fun i ↦ matrixEnd
          (scaledMonicQuadraticCompanionInput x a beta lambda i) by rfl]
    rw [freeLiftCoeff_matrixEnd]
    exact (matrixEndEquiv 2).symm_apply_apply _ |>.symm
  have hMat3 : HasSum
      (fun n ↦ freeLiftCoeffMatrix p n
        (scaledMonicQuadraticDividedDifferenceInput
          x a beta delta lambda))
      (endMatrix ((freeLift (A := RealEnd 3) p).sum
        (scaledMonicQuadraticDividedDifferenceEndInput
          x a beta delta lambda))) := by
    apply HasSum.congr_fun hMat3Raw
    intro n
    change freeLiftCoeffMatrix p n
        (scaledMonicQuadraticDividedDifferenceInput
          x a beta delta lambda) =
      (matrixEndEquiv 3).symm
        (freeLiftCoeff (A := RealEnd 3) p n
          (fun _ ↦ scaledMonicQuadraticDividedDifferenceEndInput
            x a beta delta lambda))
    rw [show scaledMonicQuadraticDividedDifferenceEndInput
          x a beta delta lambda =
        fun i ↦ matrixEnd
          (scaledMonicQuadraticDividedDifferenceInput
            x a beta delta lambda i) by rfl]
    rw [freeLiftCoeff_matrixEnd]
    exact (matrixEndEquiv 3).symm_apply_apply _ |>.symm
  exact IsScaledMonicQuadraticDividedDifference.hasSum
    (fun n ↦
      isScaledMonicQuadraticDividedDifference_freeLiftCoeffMatrix
        p n x a beta delta lambda hlambda)
    hs hMat3 hMat2

/-- Algebraic extraction of the actual monic division identity from the
first scaled divided-difference equation. -/
theorem IsScaledMonicQuadraticDividedDifference.division_identity
    {a beta b delta lambda s : ℝ}
    {X : Matrix (Fin 3) (Fin 3) ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hrel : IsScaledMonicQuadraticDividedDifference
      a beta b delta lambda s X A)
    (hdelta : delta ≠ 0) (hlambda : lambda ≠ 0) :
    s = (b ^ 2 - a * b + beta) *
        (X 0 1 / (delta * lambda)) +
      A 0 0 + b * (A 1 0 / lambda) := by
  have hd := hrel.divided0
  field_simp [hdelta, hlambda] at hd ⊢
  linear_combination hd

end

end ProofProject
