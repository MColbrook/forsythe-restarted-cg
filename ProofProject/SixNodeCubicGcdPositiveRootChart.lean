module

public import ProofProject.SixNodeCubicGcdMorseRoots

@[expose] public section


/-!
# Positive-root coefficient chart at a cubic-gcd collision

The three independently chosen positive Morse roots give local
coordinates on the three lower coefficients of the incoming monic cubic.
The derivative is a diagonal root displacement followed by the usual
Vandermonde coefficient map. Its invertibility uses only the nonzero Morse
slopes and the three distinct tied roots.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 3000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- The centered lower coefficients of the cubic selecting the three
positive Morse branches. -/
def positiveCubicCoefficientMap
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j ↦ (d.positiveCubic q).coeff (j : ℕ) -
    (d.positiveCubic 0).coeff (j : ℕ)

@[simp]
theorem positiveCubicCoefficientMap_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    d.positiveCubicCoefficientMap 0 = 0 := by
  funext j
  simp [positiveCubicCoefficientMap]

private theorem three_linear_factors_coeff_zero_cubicGcd
    (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 0 =
      -(x * y * z) := by
  simp [Polynomial.coeff_mul]

private theorem three_linear_factors_coeff_one_cubicGcd
    (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 1 =
      x * y + x * z + y * z := by
  rw [show 1 = 0 + 1 by norm_num, Polynomial.coeff_mul_X_sub_C]
  rw [show 1 = 0 + 1 by norm_num, Polynomial.coeff_X_sub_C_mul]
  simp
  ring

private theorem three_linear_factors_coeff_two_cubicGcd
    (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 2 =
      -(x + y + z) := by
  have hp₁ : ((X - C x) * (X - C y)).coeff 1 = -(x + y) := by
    rw [show 1 = 0 + 1 by norm_num, Polynomial.coeff_X_sub_C_mul]
    simp
    ring
  have hp₂ : ((X - C x) * (X - C y)).coeff 2 = 1 := by
    rw [show 2 = 1 + 1 by norm_num, Polynomial.coeff_X_sub_C_mul]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_C]
    norm_num
  rw [show 2 = 1 + 1 by norm_num, Polynomial.coeff_mul_X_sub_C]
  rw [hp₁, hp₂]
  ring

/-- Smoothness of the independent positive-root coefficient map. -/
theorem positiveCubicCoefficientMap_contDiffAt
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    ContDiffAt ℝ ⊤ d.positiveCubicCoefficientMap 0 := by
  let t₀ : (Fin 3 → ℝ) → ℝ := fun q ↦ d.root (q 0) 0
  let t₁ : (Fin 3 → ℝ) → ℝ := fun q ↦ d.root (q 1) 2
  let t₂ : (Fin 3 → ℝ) → ℝ := fun q ↦ d.root (q 2) 4
  have ht₀ : ContDiffAt ℝ ⊤ t₀ 0 := by
    change ContDiffAt ℝ ⊤
      ((fun q : ℝ ↦ d.root q 0) ∘ fun q : Fin 3 → ℝ ↦ q 0) 0
    exact (d.root_analyticAt 0).contDiffAt.comp 0 (by fun_prop)
  have ht₁ : ContDiffAt ℝ ⊤ t₁ 0 := by
    change ContDiffAt ℝ ⊤
      ((fun q : ℝ ↦ d.root q 2) ∘ fun q : Fin 3 → ℝ ↦ q 1) 0
    exact (d.root_analyticAt 2).contDiffAt.comp 0 (by fun_prop)
  have ht₂ : ContDiffAt ℝ ⊤ t₂ 0 := by
    change ContDiffAt ℝ ⊤
      ((fun q : ℝ ↦ d.root q 4) ∘ fun q : Fin 3 → ℝ ↦ q 2) 0
    exact (d.root_analyticAt 4).contDiffAt.comp 0 (by fun_prop)
  have hroot₀ : d.root 0 0 = r₀ := by
    simpa using congrFun d.root_zero 0
  have hroot₁ : d.root 0 2 = r₁ := by
    simpa using congrFun d.root_zero 2
  have hroot₂ : d.root 0 4 = r₂ := by
    simpa using congrFun d.root_zero 4
  rw [contDiffAt_pi]
  intro j
  fin_cases j
  · have heq :
        (fun q ↦ d.positiveCubicCoefficientMap q (0 : Fin 3)) =
          fun q ↦ -(t₀ q * t₁ q * t₂ q) + r₀ * r₁ * r₂ := by
      funext q
      simp only [positiveCubicCoefficientMap, positiveCubic]
      change
        ((X - C (d.root (q 0) 0)) * (X - C (d.root (q 1) 2)) *
            (X - C (d.root (q 2) 4))).coeff 0 -
          ((X - C (d.root 0 0)) * (X - C (d.root 0 2)) *
            (X - C (d.root 0 4))).coeff 0 = _
      rw [three_linear_factors_coeff_zero_cubicGcd,
        three_linear_factors_coeff_zero_cubicGcd, hroot₀, hroot₁,
        hroot₂]
      simp only [t₀, t₁, t₂]
      ring
    change ContDiffAt ℝ ⊤
      (fun q ↦ d.positiveCubicCoefficientMap q (0 : Fin 3)) 0
    rw [heq]
    fun_prop
  · have heq :
        (fun q ↦ d.positiveCubicCoefficientMap q (1 : Fin 3)) =
          fun q ↦
            t₀ q * t₁ q + t₀ q * t₂ q + t₁ q * t₂ q -
              (r₀ * r₁ + r₀ * r₂ + r₁ * r₂) := by
      funext q
      simp only [positiveCubicCoefficientMap, positiveCubic]
      change
        ((X - C (d.root (q 0) 0)) * (X - C (d.root (q 1) 2)) *
            (X - C (d.root (q 2) 4))).coeff 1 -
          ((X - C (d.root 0 0)) * (X - C (d.root 0 2)) *
            (X - C (d.root 0 4))).coeff 1 = _
      rw [three_linear_factors_coeff_one_cubicGcd,
        three_linear_factors_coeff_one_cubicGcd, hroot₀, hroot₁,
        hroot₂]
    change ContDiffAt ℝ ⊤
      (fun q ↦ d.positiveCubicCoefficientMap q (1 : Fin 3)) 0
    rw [heq]
    fun_prop
  · have heq :
        (fun q ↦ d.positiveCubicCoefficientMap q (2 : Fin 3)) =
          fun q ↦ -(t₀ q + t₁ q + t₂ q) + (r₀ + r₁ + r₂) := by
      funext q
      simp only [positiveCubicCoefficientMap, positiveCubic]
      change
        ((X - C (d.root (q 0) 0)) * (X - C (d.root (q 1) 2)) *
            (X - C (d.root (q 2) 4))).coeff 2 -
          ((X - C (d.root 0 0)) * (X - C (d.root 0 2)) *
            (X - C (d.root 0 4))).coeff 2 = _
      rw [three_linear_factors_coeff_two_cubicGcd,
        three_linear_factors_coeff_two_cubicGcd, hroot₀, hroot₁,
        hroot₂]
      simp only [t₀, t₁, t₂]
      ring
    change ContDiffAt ℝ ⊤
      (fun q ↦ d.positiveCubicCoefficientMap q (2 : Fin 3)) 0
    rw [heq]
    fun_prop

/-- The actual derivative of the positive-root coefficient map. -/
noncomputable def positiveCubicCoefficientFDeriv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  fderiv ℝ d.positiveCubicCoefficientMap 0

theorem hasFDerivAt_positiveCubicCoefficientMap
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂) :
    HasFDerivAt d.positiveCubicCoefficientMap
      d.positiveCubicCoefficientFDeriv 0 :=
  d.positiveCubicCoefficientMap_contDiffAt.differentiableAt
    (by norm_num) |>.hasFDerivAt

/-- Explicit action of the coefficient differential.  This is the
Vandermonde differential, with the three nonzero Morse slopes on its
columns. -/
theorem positiveCubicCoefficientFDeriv_apply
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (q : Fin 3 → ℝ) :
    d.positiveCubicCoefficientFDeriv q =
      ![-(deriv (fun t ↦ d.root t 0) 0 * q 0 * r₁ * r₂ +
          r₀ * deriv (fun t ↦ d.root t 2) 0 * q 1 * r₂ +
          r₀ * r₁ * deriv (fun t ↦ d.root t 4) 0 * q 2),
        deriv (fun t ↦ d.root t 0) 0 * q 0 * (r₁ + r₂) +
          deriv (fun t ↦ d.root t 2) 0 * q 1 * (r₀ + r₂) +
          deriv (fun t ↦ d.root t 4) 0 * q 2 * (r₀ + r₁),
        -(deriv (fun t ↦ d.root t 0) 0 * q 0 +
          deriv (fun t ↦ d.root t 2) 0 * q 1 +
          deriv (fun t ↦ d.root t 4) 0 * q 2)] := by
  let line : ℝ → (Fin 3 → ℝ) := fun t ↦ t • q
  have hline : HasDerivAt line q 0 := by
    have h := (hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ))).smul_const q
    change HasDerivAt (fun t : ℝ ↦ t • q) (1 • q) 0 at h
    simpa only [line, one_smul] using h
  have hcomp :=
    d.hasFDerivAt_positiveCubicCoefficientMap.comp_hasDerivAt_of_eq
      0 hline (by simp [line])
  change HasDerivAt (fun t ↦ d.positiveCubicCoefficientMap (line t))
    (d.positiveCubicCoefficientFDeriv q) 0 at hcomp
  let x₀ : ℝ → ℝ := fun t ↦ d.root (t * q 0) 0
  let x₁ : ℝ → ℝ := fun t ↦ d.root (t * q 1) 2
  let x₂ : ℝ → ℝ := fun t ↦ d.root (t * q 2) 4
  have hx₀ : HasDerivAt x₀
      (deriv (fun u ↦ d.root u 0) 0 * q 0) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ t * q 0) (q 0) 0 := by
      simpa using
        ((hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ))).mul_const (q 0))
    have hraw := HasDerivAt.scomp_of_eq (x := (0 : ℝ)) (y := (0 : ℝ))
      (d.root_analyticAt 0).differentiableAt.hasDerivAt hinner (by simp)
    change HasDerivAt (fun t ↦ d.root (t * q 0) 0)
      (q 0 • deriv (fun u ↦ d.root u 0) 0) 0 at hraw
    simpa only [x₀, smul_eq_mul, mul_comm] using hraw
  have hx₁ : HasDerivAt x₁
      (deriv (fun u ↦ d.root u 2) 0 * q 1) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ t * q 1) (q 1) 0 := by
      simpa using
        ((hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ))).mul_const (q 1))
    have hraw := HasDerivAt.scomp_of_eq (x := (0 : ℝ)) (y := (0 : ℝ))
      (d.root_analyticAt 2).differentiableAt.hasDerivAt hinner (by simp)
    change HasDerivAt (fun t ↦ d.root (t * q 1) 2)
      (q 1 • deriv (fun u ↦ d.root u 2) 0) 0 at hraw
    simpa only [x₁, smul_eq_mul, mul_comm] using hraw
  have hx₂ : HasDerivAt x₂
      (deriv (fun u ↦ d.root u 4) 0 * q 2) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ t * q 2) (q 2) 0 := by
      simpa using
        ((hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ))).mul_const (q 2))
    have hraw := HasDerivAt.scomp_of_eq (x := (0 : ℝ)) (y := (0 : ℝ))
      (d.root_analyticAt 4).differentiableAt.hasDerivAt hinner (by simp)
    change HasDerivAt (fun t ↦ d.root (t * q 2) 4)
      (q 2 • deriv (fun u ↦ d.root u 4) 0) 0 at hraw
    simpa only [x₂, smul_eq_mul, mul_comm] using hraw
  have hrawRoot₀ : d.root 0 0 = r₀ := by
    simpa using congrFun d.root_zero 0
  have hrawRoot₁ : d.root 0 2 = r₁ := by
    simpa using congrFun d.root_zero 2
  have hrawRoot₂ : d.root 0 4 = r₂ := by
    simpa using congrFun d.root_zero 4
  have hroot₀ : x₀ 0 = r₀ := by
    dsimp only [x₀]
    simpa using congrFun d.root_zero 0
  have hroot₁ : x₁ 0 = r₁ := by
    dsimp only [x₁]
    simpa using congrFun d.root_zero 2
  have hroot₂ : x₂ 0 = r₂ := by
    dsimp only [x₂]
    simpa using congrFun d.root_zero 4
  have hdirect : HasDerivAt
      (fun t ↦ d.positiveCubicCoefficientMap (line t))
      ![-(deriv (fun u ↦ d.root u 0) 0 * q 0 * r₁ * r₂ +
          r₀ * deriv (fun u ↦ d.root u 2) 0 * q 1 * r₂ +
          r₀ * r₁ * deriv (fun u ↦ d.root u 4) 0 * q 2),
        deriv (fun u ↦ d.root u 0) 0 * q 0 * (r₁ + r₂) +
          deriv (fun u ↦ d.root u 2) 0 * q 1 * (r₀ + r₂) +
          deriv (fun u ↦ d.root u 4) 0 * q 2 * (r₀ + r₁),
        -(deriv (fun u ↦ d.root u 0) 0 * q 0 +
          deriv (fun u ↦ d.root u 2) 0 * q 1 +
          deriv (fun u ↦ d.root u 4) 0 * q 2)] 0 := by
    rw [hasDerivAt_pi]
    intro j
    fin_cases j
    · change HasDerivAt
        (fun t ↦ d.positiveCubicCoefficientMap (line t) (0 : Fin 3))
        (-(deriv (fun u ↦ d.root u 0) 0 * q 0 * r₁ * r₂ +
          r₀ * deriv (fun u ↦ d.root u 2) 0 * q 1 * r₂ +
          r₀ * r₁ * deriv (fun u ↦ d.root u 4) 0 * q 2)) 0
      have hraw := ((hx₀.mul hx₁).mul hx₂).neg.add_const
          (r₀ * r₁ * r₂)
      have heq :
          (fun t ↦ d.positiveCubicCoefficientMap (line t) (0 : Fin 3)) =
            fun t ↦ -(x₀ t * x₁ t * x₂ t) + r₀ * r₁ * r₂ := by
        funext t
        simp only [positiveCubicCoefficientMap, positiveCubic, line,
          Pi.smul_apply, smul_eq_mul]
        change
          ((X - C (d.root (t * q 0) 0)) *
              (X - C (d.root (t * q 1) 2)) *
              (X - C (d.root (t * q 2) 4))).coeff 0 -
          ((X - C (d.root 0 0)) * (X - C (d.root 0 2)) *
            (X - C (d.root 0 4))).coeff 0 = _
        rw [three_linear_factors_coeff_zero_cubicGcd]
        rw [three_linear_factors_coeff_zero_cubicGcd, hrawRoot₀,
          hrawRoot₁, hrawRoot₂]
        dsimp only [x₀, x₁, x₂]
        ring
      have hder :
          -((deriv (fun u ↦ d.root u 0) 0 * q 0 * x₁ 0 +
              x₀ 0 * (deriv (fun u ↦ d.root u 2) 0 * q 1)) * x₂ 0 +
            (x₀ * x₁) 0 * (deriv (fun u ↦ d.root u 4) 0 * q 2)) =
            -(deriv (fun u ↦ d.root u 0) 0 * q 0 * r₁ * r₂ +
              r₀ * deriv (fun u ↦ d.root u 2) 0 * q 1 * r₂ +
              r₀ * r₁ * deriv (fun u ↦ d.root u 4) 0 * q 2) := by
        simp only [Pi.mul_apply, hroot₀, hroot₁, hroot₂]
        ring
      rw [heq, ← hder]
      exact hraw
    · change HasDerivAt
        (fun t ↦ d.positiveCubicCoefficientMap (line t) (1 : Fin 3))
        (deriv (fun u ↦ d.root u 0) 0 * q 0 * (r₁ + r₂) +
          deriv (fun u ↦ d.root u 2) 0 * q 1 * (r₀ + r₂) +
          deriv (fun u ↦ d.root u 4) 0 * q 2 * (r₀ + r₁)) 0
      have hraw :=
          (((hx₀.mul hx₁).add (hx₀.mul hx₂)).add
            (hx₁.mul hx₂)).sub_const
              (r₀ * r₁ + r₀ * r₂ + r₁ * r₂)
      have heq :
          (fun t ↦ d.positiveCubicCoefficientMap (line t) (1 : Fin 3)) =
            fun t ↦ x₀ t * x₁ t + x₀ t * x₂ t + x₁ t * x₂ t -
              (r₀ * r₁ + r₀ * r₂ + r₁ * r₂) := by
        funext t
        simp only [positiveCubicCoefficientMap, positiveCubic, line,
          Pi.smul_apply, smul_eq_mul]
        change
          ((X - C (d.root (t * q 0) 0)) *
              (X - C (d.root (t * q 1) 2)) *
              (X - C (d.root (t * q 2) 4))).coeff 1 -
          ((X - C (d.root 0 0)) * (X - C (d.root 0 2)) *
            (X - C (d.root 0 4))).coeff 1 = _
        rw [three_linear_factors_coeff_one_cubicGcd]
        rw [three_linear_factors_coeff_one_cubicGcd, hrawRoot₀,
          hrawRoot₁, hrawRoot₂]
      have hder :
          deriv (fun u ↦ d.root u 0) 0 * q 0 * x₁ 0 +
              x₀ 0 * (deriv (fun u ↦ d.root u 2) 0 * q 1) +
            (deriv (fun u ↦ d.root u 0) 0 * q 0 * x₂ 0 +
              x₀ 0 * (deriv (fun u ↦ d.root u 4) 0 * q 2)) +
            (deriv (fun u ↦ d.root u 2) 0 * q 1 * x₂ 0 +
              x₁ 0 * (deriv (fun u ↦ d.root u 4) 0 * q 2)) =
          deriv (fun u ↦ d.root u 0) 0 * q 0 * (r₁ + r₂) +
            deriv (fun u ↦ d.root u 2) 0 * q 1 * (r₀ + r₂) +
            deriv (fun u ↦ d.root u 4) 0 * q 2 * (r₀ + r₁) := by
        rw [hroot₀, hroot₁, hroot₂]
        ring
      rw [heq, ← hder]
      exact hraw
    · change HasDerivAt
        (fun t ↦ d.positiveCubicCoefficientMap (line t) (2 : Fin 3))
        (-(deriv (fun u ↦ d.root u 0) 0 * q 0 +
          deriv (fun u ↦ d.root u 2) 0 * q 1 +
          deriv (fun u ↦ d.root u 4) 0 * q 2)) 0
      have hraw := ((hx₀.add hx₁).add hx₂).neg.add_const
          (r₀ + r₁ + r₂)
      have heq :
          (fun t ↦ d.positiveCubicCoefficientMap (line t) (2 : Fin 3)) =
            fun t ↦ -(x₀ t + x₁ t + x₂ t) + (r₀ + r₁ + r₂) := by
        funext t
        simp only [positiveCubicCoefficientMap, positiveCubic, line,
          Pi.smul_apply, smul_eq_mul]
        change
          ((X - C (d.root (t * q 0) 0)) *
              (X - C (d.root (t * q 1) 2)) *
              (X - C (d.root (t * q 2) 4))).coeff 2 -
          ((X - C (d.root 0 0)) * (X - C (d.root 0 2)) *
            (X - C (d.root 0 4))).coeff 2 = _
        rw [three_linear_factors_coeff_two_cubicGcd]
        rw [three_linear_factors_coeff_two_cubicGcd, hrawRoot₀,
          hrawRoot₁, hrawRoot₂]
        dsimp only [x₀, x₁, x₂]
        ring
      rw [heq]
      exact hraw
  exact hcomp.deriv.symm.trans hdirect.deriv

/-- The coefficient differential has trivial kernel.  Algebraically this
is the Vandermonde determinant, factored into the three nonzero Morse
slopes and the three pairwise root differences. -/
theorem positiveCubicCoefficientFDeriv_ker_eq_zero
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂)
    (q : Fin 3 → ℝ)
    (hq : d.positiveCubicCoefficientFDeriv q = 0) :
    q = 0 := by
  rw [d.positiveCubicCoefficientFDeriv_apply] at hq
  have h₀ := congrFun hq (0 : Fin 3)
  have h₁ := congrFun hq (1 : Fin 3)
  have h₂ := congrFun hq (2 : Fin 3)
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h₀
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h₁
  simp only [Matrix.cons_val_two, Matrix.cons_val_one,
    Matrix.cons_val_zero, Pi.zero_apply] at h₂
  change -(deriv (fun t ↦ d.root t 0) 0 * q 0 +
    deriv (fun t ↦ d.root t 2) 0 * q 1 +
    deriv (fun t ↦ d.root t 4) 0 * q 2) = 0 at h₂
  let s₀ := deriv (fun t ↦ d.root t 0) 0
  let s₁ := deriv (fun t ↦ d.root t 2) 0
  let s₂ := deriv (fun t ↦ d.root t 4) 0
  have he₀ : s₀ * q 0 * r₁ * r₂ + r₀ * s₁ * q 1 * r₂ +
      r₀ * r₁ * s₂ * q 2 = 0 := by
    dsimp only [s₀, s₁, s₂]
    linarith
  have he₁ : s₀ * q 0 * (r₁ + r₂) + s₁ * q 1 * (r₀ + r₂) +
      s₂ * q 2 * (r₀ + r₁) = 0 := by
    dsimp only [s₀, s₁, s₂]
    exact h₁
  have he₂ : s₀ * q 0 + s₁ * q 1 + s₂ * q 2 = 0 := by
    dsimp only [s₀, s₁, s₂]
    linarith
  have hp₀ : (s₀ * q 0) * ((r₀ - r₁) * (r₀ - r₂)) = 0 := by
    linear_combination he₀ - r₀ * he₁ + r₀ ^ 2 * he₂
  have hp₁ : (s₁ * q 1) * ((r₁ - r₀) * (r₁ - r₂)) = 0 := by
    linear_combination he₀ - r₁ * he₁ + r₁ ^ 2 * he₂
  have hp₂ : (s₂ * q 2) * ((r₂ - r₀) * (r₂ - r₁)) = 0 := by
    linear_combination he₀ - r₂ * he₁ + r₂ ^ 2 * he₂
  have hs₀ : s₀ ≠ 0 := d.tied_firstJets.1
  have hs₁ : s₁ ≠ 0 := d.tied_firstJets.2.2.1
  have hs₂ : s₂ ≠ 0 := d.tied_firstJets.2.2.2.2.1
  have hq₀ : q 0 = 0 := by
    have hsq : s₀ * q 0 = 0 :=
      (mul_eq_zero.mp hp₀).resolve_right
        (mul_ne_zero (sub_ne_zero.mpr hr₀r₁) (sub_ne_zero.mpr hr₀r₂))
    exact (mul_eq_zero.mp hsq).resolve_left hs₀
  have hq₁ : q 1 = 0 := by
    have hsq : s₁ * q 1 = 0 :=
      (mul_eq_zero.mp hp₁).resolve_right
        (mul_ne_zero (sub_ne_zero.mpr hr₀r₁.symm)
          (sub_ne_zero.mpr hr₁r₂))
    exact (mul_eq_zero.mp hsq).resolve_left hs₁
  have hq₂ : q 2 = 0 := by
    have hsq : s₂ * q 2 = 0 :=
      (mul_eq_zero.mp hp₂).resolve_right
        (mul_ne_zero (sub_ne_zero.mpr hr₀r₂.symm)
          (sub_ne_zero.mpr hr₁r₂.symm))
    exact (mul_eq_zero.mp hsq).resolve_left hs₂
  funext i
  fin_cases i <;> simp [hq₀, hq₁, hq₂]

/-- The positive-root coefficient differential is injective. -/
theorem positiveCubicCoefficientFDeriv_injective
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂) :
    Function.Injective d.positiveCubicCoefficientFDeriv := by
  intro q q' hqq'
  have hzero : d.positiveCubicCoefficientFDeriv (q - q') = 0 := by
    rw [map_sub, hqq', sub_self]
  exact sub_eq_zero.mp
    (d.positiveCubicCoefficientFDeriv_ker_eq_zero
      hr₀r₁ hr₀r₂ hr₁r₂ (q - q') hzero)

/-- The positive-root coefficient differential, packaged as the local
linear equivalence used by the inverse function theorem. -/
noncomputable def positiveCubicCoefficientLinearEquiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂) :
    (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := by
  let L := d.positiveCubicCoefficientFDeriv
  have hinj : Function.Injective L :=
    d.positiveCubicCoefficientFDeriv_injective hr₀r₁ hr₀r₂ hr₁r₂
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) =
      Module.finrank ℝ (Fin 3 → ℝ) := rfl
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) hdim).mp hinj
  exact (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv

theorem positiveCubicCoefficientLinearEquiv_coe
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂) :
    (d.positiveCubicCoefficientLinearEquiv hr₀r₁ hr₀r₂ hr₁r₂ :
      (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) =
        d.positiveCubicCoefficientFDeriv := by
  rfl

theorem hasFDerivAt_positiveCubicCoefficientMap_equiv
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀r₂ : r₀ ≠ r₂)
    (hr₁r₂ : r₁ ≠ r₂) :
    HasFDerivAt d.positiveCubicCoefficientMap
      (d.positiveCubicCoefficientLinearEquiv hr₀r₁ hr₀r₂ hr₁r₂ :
        (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) 0 := by
  rw [positiveCubicCoefficientLinearEquiv_coe]
  exact d.hasFDerivAt_positiveCubicCoefficientMap

end SixNodeCubicGcdSplitRootData

end

end ProofProject
