module

public import ProofProject.SixNodeQuadraticGcdAllocationBranches

@[expose] public section


/-!
# A two-parameter crossed cubic chart at a quadratic-gcd collision

The two Morse parameters are combined as `u+v` at the first common root
and `u-v` at the second.  The third coordinate translates the simple root.
On `v=0` this is the same allocation; on `u=0` it is the mixed allocation.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

/-- Coordinates `(u,v,z)` for the incoming cubic. -/
abbrev SixNodeQuadraticGcdCrossedCubicParameter := (ℝ × ℝ) × ℝ

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- The monic incoming cubic in crossed Morse coordinates.  Its first two
roots have Morse parameters `u+v` and `u-v`; `z` translates the simple
root and supplies the transverse third direction. -/
def crossedIncomingCubic
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (p : SixNodeQuadraticGcdCrossedCubicParameter) : Polynomial ℝ :=
  (X - C (d.root (p.1.1 + p.1.2) 0)) *
    (X - C (d.root (p.1.1 - p.1.2) 2)) *
      (X - C (d.root (p.1.1 + p.1.2) 4 + p.2))

theorem crossedIncomingCubic_isMonicOfDegree
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (p : SixNodeQuadraticGcdCrossedCubicParameter) :
    (d.crossedIncomingCubic p).IsMonicOfDegree 3 := by
  unfold crossedIncomingCubic
  exact ((isMonicOfDegree_X_sub_one _).mul
    (isMonicOfDegree_X_sub_one _)).mul
      (isMonicOfDegree_X_sub_one _)

@[simp]
theorem crossedIncomingCubic_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.crossedIncomingCubic 0 =
      (X - C r₀) * (X - C r₁) * (X - C a) := by
  simp [crossedIncomingCubic, d.root_zero]

@[simp]
theorem crossedIncomingCubic_same_axis
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (u : ℝ) :
    d.crossedIncomingCubic ((u, 0), 0) =
      sixNodeQuadraticGcdSameLeft (d.root u) := by
  simp [crossedIncomingCubic, sixNodeQuadraticGcdSameLeft]

@[simp]
theorem crossedIncomingCubic_mixed_axis
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (v : ℝ) :
    d.crossedIncomingCubic ((0, v), 0) =
      sixNodeQuadraticGcdMixedLeft (d.root v) := by
  unfold crossedIncomingCubic sixNodeQuadraticGcdMixedLeft
  rw [show d.root (0 - v) 2 = d.root v 3 by
    simpa using (d.tied_oppositeBranches v).2]
  simp

/-- The lower three coefficients of the crossed incoming cubic. -/
def crossedIncomingCoefficients
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (p : SixNodeQuadraticGcdCrossedCubicParameter) : Fin 3 → ℝ :=
  fun j ↦ (d.crossedIncomingCubic p).coeff (j : ℕ)

@[simp]
theorem crossedIncomingCoefficients_zero
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    d.crossedIncomingCoefficients 0 = fun j ↦
      ((X - C r₀) * (X - C r₁) * (X - C a)).coeff (j : ℕ) := by
  funext j
  simp [crossedIncomingCoefficients]

@[simp] private theorem three_linear_factors_coeff_zero
    (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 0 =
      -(x * y * z) := by
  simp [Polynomial.coeff_mul]

@[simp] private theorem three_linear_factors_coeff_one
    (x y z : ℝ) :
    ((X - C x) * (X - C y) * (X - C z)).coeff 1 =
      x * y + x * z + y * z := by
  rw [show 1 = 0 + 1 by norm_num, Polynomial.coeff_mul_X_sub_C]
  rw [show 1 = 0 + 1 by norm_num, Polynomial.coeff_X_sub_C_mul]
  simp
  ring

@[simp] private theorem three_linear_factors_coeff_two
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

theorem crossedIncomingCoefficients_contDiffAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :
    ContDiffAt ℝ ⊤ d.crossedIncomingCoefficients 0 := by
  let t₀ : SixNodeQuadraticGcdCrossedCubicParameter → ℝ :=
    fun p ↦ d.root (p.1.1 + p.1.2) 0
  let t₁ : SixNodeQuadraticGcdCrossedCubicParameter → ℝ :=
    fun p ↦ d.root (p.1.1 - p.1.2) 2
  let t₂ : SixNodeQuadraticGcdCrossedCubicParameter → ℝ :=
    fun p ↦ d.root (p.1.1 + p.1.2) 4 + p.2
  have hadd : ContDiffAt ℝ ⊤
      (fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦
        p.1.1 + p.1.2) 0 := by fun_prop
  have hsub : ContDiffAt ℝ ⊤
      (fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦
        p.1.1 - p.1.2) 0 := by fun_prop
  have ht₀ : ContDiffAt ℝ ⊤ t₀ 0 := by
    have houter : ContDiffAt ℝ ⊤ (fun q ↦ d.root q 0)
        (((0 : SixNodeQuadraticGcdCrossedCubicParameter).1.1) +
          (0 : SixNodeQuadraticGcdCrossedCubicParameter).1.2) := by
      simpa using (d.root_analyticAt 0).contDiffAt
    change ContDiffAt ℝ ⊤
      ((fun q ↦ d.root q 0) ∘
        fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦ p.1.1 + p.1.2) 0
    exact houter.comp
      (f := fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦ p.1.1 + p.1.2)
      0 hadd
  have ht₁ : ContDiffAt ℝ ⊤ t₁ 0 := by
    have houter : ContDiffAt ℝ ⊤ (fun q ↦ d.root q 2)
        (((0 : SixNodeQuadraticGcdCrossedCubicParameter).1.1) -
          (0 : SixNodeQuadraticGcdCrossedCubicParameter).1.2) := by
      simpa using (d.root_analyticAt 2).contDiffAt
    change ContDiffAt ℝ ⊤
      ((fun q ↦ d.root q 2) ∘
        fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦ p.1.1 - p.1.2) 0
    exact houter.comp
      (f := fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦ p.1.1 - p.1.2)
      0 hsub
  have ht₂ : ContDiffAt ℝ ⊤ t₂ 0 := by
    have hroot : ContDiffAt ℝ ⊤
        (fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦
          d.root (p.1.1 + p.1.2) 4) 0 := by
      change ContDiffAt ℝ ⊤
        ((fun q ↦ d.root q 4) ∘
          fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦ p.1.1 + p.1.2) 0
      have houter : ContDiffAt ℝ ⊤ (fun q ↦ d.root q 4)
          (((0 : SixNodeQuadraticGcdCrossedCubicParameter).1.1) +
            (0 : SixNodeQuadraticGcdCrossedCubicParameter).1.2) := by
        simpa using (d.root_analyticAt 4).contDiffAt
      exact houter.comp
        (f := fun p : SixNodeQuadraticGcdCrossedCubicParameter ↦ p.1.1 + p.1.2)
        0 hadd
    exact hroot.add (by fun_prop)
  rw [contDiffAt_pi]
  intro j
  fin_cases j
  · change ContDiffAt ℝ ⊤
      (fun p ↦ d.crossedIncomingCoefficients p (0 : Fin 3)) 0
    have heq : (fun p ↦ d.crossedIncomingCoefficients p (0 : Fin 3)) =
        fun p ↦ -(t₀ p * t₁ p * t₂ p) := by
      funext p
      simpa [crossedIncomingCoefficients, crossedIncomingCubic, t₀, t₁,
        t₂] using three_linear_factors_coeff_zero (t₀ p) (t₁ p) (t₂ p)
    rw [heq]
    exact ((ht₀.mul ht₁).mul ht₂).neg
  · change ContDiffAt ℝ ⊤
      (fun p ↦ d.crossedIncomingCoefficients p (1 : Fin 3)) 0
    have heq : (fun p ↦ d.crossedIncomingCoefficients p (1 : Fin 3)) =
      fun p ↦ t₀ p * t₁ p + t₀ p * t₂ p +
          t₁ p * t₂ p := by
      funext p
      simpa [crossedIncomingCoefficients, crossedIncomingCubic, t₀, t₁,
        t₂] using three_linear_factors_coeff_one (t₀ p) (t₁ p) (t₂ p)
    rw [heq]
    exact ((ht₀.mul ht₁).add (ht₀.mul ht₂)).add
      (ht₁.mul ht₂)
  · change ContDiffAt ℝ ⊤
      (fun p ↦ d.crossedIncomingCoefficients p (2 : Fin 3)) 0
    have heq : (fun p ↦ d.crossedIncomingCoefficients p (2 : Fin 3)) =
        fun p ↦ -(t₀ p + t₁ p + t₂ p) := by
      funext p
      simpa [crossedIncomingCoefficients, crossedIncomingCubic, t₀, t₁,
        t₂] using three_linear_factors_coeff_two (t₀ p) (t₁ p) (t₂ p)
    rw [heq]
    exact ((ht₀.add ht₁).add ht₂).neg

/-- The actual derivative of the crossed coefficient map. -/
noncomputable def crossedIncomingCoefficientsFDeriv
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b) :=
  fderiv ℝ d.crossedIncomingCoefficients 0

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
