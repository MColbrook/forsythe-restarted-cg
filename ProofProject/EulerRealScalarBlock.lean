module

public import ProofProject.EulerComplexBackwardCoefficients
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section


/-!
# Backward evolution on a real Euler eigenspace
-/

namespace ProofProject

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shifted Euler step `I + A/(N+n+1)`. -/
def shiftedEulerOperatorStep
    (A : E →L[ℝ] E) (N n : ℕ) : E →L[ℝ] E :=
  (1 : E →L[ℝ] E) +
    (1 / shiftedEulerDenominator N n) • A

/-- Backward terminal evolution on the real `sigma` eigenspace selected by
`P`.  It is written as the real part of the generic complex coefficient. -/
def realScalarBackwardEvolution
    (P : E →L[ℝ] E) (sigma : ℝ) (N n j : ℕ) : E →L[ℝ] E :=
  (eulerBackwardCoefficient N n (sigma : ℂ) j).re • P

private theorem real_euler_multiplier_cancel_zero
    {sigma : ℝ} (N n : ℕ) (hsigma : 0 ≤ sigma) :
    (1 + sigma / shiftedEulerDenominator N n) *
        (eulerBackwardCoefficient N n (sigma : ℂ) 0).re = 1 := by
  have h := eulerStepMultiplier_mul_backwardCoefficient_zero N n
    (lambda := (sigma : ℂ)) (by simpa)
  have hmult :
      (((shiftedEulerDenominator N n : ℂ) + (sigma : ℂ)) /
          (shiftedEulerDenominator N n : ℂ)) =
        ((1 + sigma / shiftedEulerDenominator N n : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
      field_simp [shiftedEulerDenominator_ne_zero N n]
    · simp
  rw [hmult] at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.one_re] using congrArg Complex.re h

private theorem real_euler_multiplier_cancel_succ
    {sigma : ℝ} (N n j : ℕ) (hsigma : 0 ≤ sigma) :
    (1 + sigma / shiftedEulerDenominator N n) *
        (eulerBackwardCoefficient N n (sigma : ℂ) (j + 1)).re =
      (eulerBackwardCoefficient N (n + 1) (sigma : ℂ) j).re := by
  have h := eulerStepMultiplier_mul_backwardCoefficient_succ N n j
    (lambda := (sigma : ℂ)) (by simpa)
  have hmult :
      (((shiftedEulerDenominator N n : ℂ) + (sigma : ℂ)) /
          (shiftedEulerDenominator N n : ℂ)) =
        ((1 + sigma / shiftedEulerDenominator N n : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
      field_simp [shiftedEulerDenominator_ne_zero N n]
    · simp
  rw [hmult] at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using congrArg Complex.re h

/-- The Euler step cancels the diagonal real backward evolution. -/
theorem shiftedEulerOperatorStep_comp_realScalarBackwardEvolution_zero
    (A P : E →L[ℝ] E) {sigma : ℝ} (N n : ℕ)
    (hsigma : 0 ≤ sigma) (hAP : A.comp P = sigma • P) :
    (shiftedEulerOperatorStep A N n).comp
        (realScalarBackwardEvolution P sigma N n 0) = P := by
  apply ContinuousLinearMap.ext
  intro x
  have hAPx := DFunLike.congr_fun hAP x
  change A (P x) = sigma • P x at hAPx
  have hc := real_euler_multiplier_cancel_zero N n hsigma
  simp only [shiftedEulerOperatorStep, realScalarBackwardEvolution,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    map_smul]
  rw [hAPx]
  have hcoef :
      (eulerBackwardCoefficient N n (sigma : ℂ) 0).re *
          (1 + (1 / shiftedEulerDenominator N n) * sigma) = 1 := by
    rw [mul_comm]
    convert hc using 1 <;> ring
  calc
    _ = ((eulerBackwardCoefficient N n (sigma : ℂ) 0).re *
          (1 + (1 / shiftedEulerDenominator N n) * sigma)) • P x := by
      module
    _ = P x := by rw [hcoef, one_smul]

/-- One Euler step shifts a longer real backward evolution. -/
theorem shiftedEulerOperatorStep_comp_realScalarBackwardEvolution_succ
    (A P : E →L[ℝ] E) {sigma : ℝ} (N n j : ℕ)
    (hsigma : 0 ≤ sigma) (hAP : A.comp P = sigma • P) :
    (shiftedEulerOperatorStep A N n).comp
        (realScalarBackwardEvolution P sigma N n (j + 1)) =
      realScalarBackwardEvolution P sigma N (n + 1) j := by
  apply ContinuousLinearMap.ext
  intro x
  have hAPx := DFunLike.congr_fun hAP x
  change A (P x) = sigma • P x at hAPx
  have hc := real_euler_multiplier_cancel_succ N n j hsigma
  simp only [shiftedEulerOperatorStep, realScalarBackwardEvolution,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    map_smul]
  rw [hAPx]
  have hcoef :
      (eulerBackwardCoefficient N n (sigma : ℂ) (j + 1)).re *
          (1 + (1 / shiftedEulerDenominator N n) * sigma) =
        (eulerBackwardCoefficient N (n + 1) (sigma : ℂ) j).re := by
    rw [mul_comm]
    convert hc using 1 <;> ring
  calc
    _ = ((eulerBackwardCoefficient N n (sigma : ℂ) (j + 1)).re *
          (1 + (1 / shiftedEulerDenominator N n) * sigma)) • P x := by
      module
    _ = _ := by rw [hcoef]

/-- Uniform terminal norm bound on a nonnegative real eigenspace. -/
theorem norm_realScalarBackwardEvolution_le
    (P : E →L[ℝ] E) {sigma : ℝ} (N n j : ℕ) (hsigma : 0 ≤ sigma) :
    ‖realScalarBackwardEvolution P sigma N n j‖ ≤ ‖P‖ := by
  rw [realScalarBackwardEvolution, norm_smul, Real.norm_eq_abs]
  calc
    |(eulerBackwardCoefficient N n (sigma : ℂ) j).re| * ‖P‖ ≤
        ‖eulerBackwardCoefficient N n (sigma : ℂ) j‖ * ‖P‖ := by
      gcongr
      exact Complex.abs_re_le_norm _
    _ ≤ 1 * ‖P‖ := by
      gcongr
      exact norm_eulerBackwardCoefficient_le_one N n j (by simpa)
    _ = ‖P‖ := one_mul _

end

end ProofProject
