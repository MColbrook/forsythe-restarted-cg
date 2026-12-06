module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section


/-!
# Contractive backward coefficients for shifted Euler factors

For a spectral value `lambda` with nonnegative real part and the Euler step
`1 + lambda / (N+n+1)`, the backward coefficient is the finite product of
the reciprocal step factors.  The recursive presentation below matches the
two-index terminal evolution used by the discrete Green kernel.
-/

namespace ProofProject

noncomputable section

/-- The positive real denominator in the shifted Euler step. -/
def shiftedEulerDenominator (N n : ℕ) : ℝ := (N + n + 1 : ℕ)

/-- One reciprocal Euler multiplier `m / (m + lambda)`. -/
def eulerBackwardFactor (N n : ℕ) (lambda : ℂ) : ℂ :=
  (shiftedEulerDenominator N n : ℂ) /
    ((shiftedEulerDenominator N n : ℂ) + lambda)

/-- Backward propagation through `j+1` Euler steps, starting at index `n`. -/
def eulerBackwardCoefficient (N n : ℕ) (lambda : ℂ) : ℕ → ℂ
  | 0 => eulerBackwardFactor N n lambda
  | j + 1 => eulerBackwardFactor N n lambda *
      eulerBackwardCoefficient N (n + 1) lambda j

theorem shiftedEulerDenominator_pos (N n : ℕ) :
    0 < shiftedEulerDenominator N n := by
  unfold shiftedEulerDenominator
  positivity

theorem shiftedEulerDenominator_ne_zero (N n : ℕ) :
    shiftedEulerDenominator N n ≠ 0 :=
  ne_of_gt (shiftedEulerDenominator_pos N n)

theorem shiftedEuler_add_ne_zero
    (N n : ℕ) {lambda : ℂ} (hlambda : 0 ≤ lambda.re) :
    (shiftedEulerDenominator N n : ℂ) + lambda ≠ 0 := by
  intro hzero
  have hre := congrArg Complex.re hzero
  have hm := shiftedEulerDenominator_pos N n
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith

/-- Multiplying the diagonal backward coefficient by its Euler step gives
the identity scalar. -/
theorem eulerStepMultiplier_mul_backwardCoefficient_zero
    (N n : ℕ) {lambda : ℂ} (hlambda : 0 ≤ lambda.re) :
    (((shiftedEulerDenominator N n : ℂ) + lambda) /
        (shiftedEulerDenominator N n : ℂ)) *
      eulerBackwardCoefficient N n lambda 0 = 1 := by
  rw [eulerBackwardCoefficient]
  unfold eulerBackwardFactor
  field_simp [shiftedEulerDenominator_ne_zero N n,
    shiftedEuler_add_ne_zero N n hlambda]

/-- The recursive backward coefficient is exactly transported by one Euler
step. -/
theorem eulerStepMultiplier_mul_backwardCoefficient_succ
    (N n j : ℕ) {lambda : ℂ} (hlambda : 0 ≤ lambda.re) :
    (((shiftedEulerDenominator N n : ℂ) + lambda) /
        (shiftedEulerDenominator N n : ℂ)) *
      eulerBackwardCoefficient N n lambda (j + 1) =
        eulerBackwardCoefficient N (n + 1) lambda j := by
  rw [eulerBackwardCoefficient]
  unfold eulerBackwardFactor
  field_simp [shiftedEulerDenominator_ne_zero N n,
    shiftedEuler_add_ne_zero N n hlambda]

theorem shiftedEulerDenominator_le_norm_add
    (N n : ℕ) {lambda : ℂ} (hlambda : 0 ≤ lambda.re) :
    shiftedEulerDenominator N n ≤
      ‖(shiftedEulerDenominator N n : ℂ) + lambda‖ := by
  calc
    shiftedEulerDenominator N n ≤
        ((shiftedEulerDenominator N n : ℂ) + lambda).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith
    _ ≤ ‖(shiftedEulerDenominator N n : ℂ) + lambda‖ :=
      Complex.re_le_norm _

/-- Every reciprocal Euler factor is contractive in the closed right half
plane. -/
theorem norm_eulerBackwardFactor_le_one
    (N n : ℕ) {lambda : ℂ} (hlambda : 0 ≤ lambda.re) :
    ‖eulerBackwardFactor N n lambda‖ ≤ 1 := by
  rw [eulerBackwardFactor, norm_div]
  rw [Complex.norm_real, Real.norm_of_nonneg
    (le_of_lt (shiftedEulerDenominator_pos N n))]
  rw [div_le_one (norm_pos_iff.mpr (shiftedEuler_add_ne_zero N n hlambda))]
  exact shiftedEulerDenominator_le_norm_add N n hlambda

/-- Hence every finite backward coefficient has norm at most one. -/
theorem norm_eulerBackwardCoefficient_le_one
    (N n j : ℕ) {lambda : ℂ} (hlambda : 0 ≤ lambda.re) :
    ‖eulerBackwardCoefficient N n lambda j‖ ≤ 1 := by
  induction j generalizing n with
  | zero =>
      exact norm_eulerBackwardFactor_le_one N n hlambda
  | succ j ih =>
      rw [eulerBackwardCoefficient, norm_mul]
      calc
        ‖eulerBackwardFactor N n lambda‖ *
            ‖eulerBackwardCoefficient N (n + 1) lambda j‖ ≤ 1 * 1 :=
          mul_le_mul
            (norm_eulerBackwardFactor_le_one N n hlambda)
            (ih (n + 1)) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

end

end ProofProject
