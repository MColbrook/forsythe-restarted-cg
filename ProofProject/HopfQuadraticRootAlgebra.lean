module

public import Mathlib

@[expose] public section


/-!
# Algebra of the quadratic Hopf factor

For `lambda = sigma + i omega`, put
`theta = lambda (lambda - 1) = a + i b`.  A nonreal root of
`theta^2 - tau theta + K` has `tau = 2a` and `K = a^2+b^2`.
Consequently the scalar Hopf functional is exactly `a+b^2`, the expression
whose derivative isolates the real spectral crossing.
-/

namespace ProofProject

noncomputable section

/-- Purely real form of the quadratic-root calculation. -/
theorem hopfFunctional_eq_crossingExpression_of_realQuadraticRoot
    (tau K sigma omega : ℝ)
    (hreal :
      let a := sigma ^ 2 - sigma - omega ^ 2
      let b := omega * (2 * sigma - 1)
      a ^ 2 - b ^ 2 - tau * a + K = 0)
    (himag :
      let a := sigma ^ 2 - sigma - omega ^ 2
      let b := omega * (2 * sigma - 1)
      2 * a * b - tau * b = 0)
    (hb : omega * (2 * sigma - 1) ≠ 0) :
    tau / 2 - (tau ^ 2 - 4 * K) / 4 =
      sigma ^ 2 - sigma - omega ^ 2 +
        (omega * (2 * sigma - 1)) ^ 2 := by
  let a := sigma ^ 2 - sigma - omega ^ 2
  let b := omega * (2 * sigma - 1)
  change a ^ 2 - b ^ 2 - tau * a + K = 0 at hreal
  change 2 * a * b - tau * b = 0 at himag
  have hb' : b ≠ 0 := by simpa only [b] using hb
  have hfactor : (2 * a - tau) * b = 0 := by
    calc
      (2 * a - tau) * b = 2 * a * b - tau * b := by ring
      _ = 0 := himag
  have htau : tau = 2 * a := by
    have := (mul_eq_zero.mp hfactor).resolve_right hb'
    linarith
  have hK : K = a ^ 2 + b ^ 2 := by
    rw [htau] at hreal
    nlinarith
  change tau / 2 - (tau ^ 2 - 4 * K) / 4 = a + b ^ 2
  rw [htau, hK]
  ring

/-- Complex wrapper: a nonreal root of the quadratic theta factor implies
the exact real Hopf-functional identity. -/
theorem hopfFunctional_eq_crossingExpression_of_complexQuadraticRoot
    (tau K sigma omega : ℝ)
    (hroot :
      let lambda : ℂ := (sigma : ℂ) + (omega : ℂ) * Complex.I
      let theta := lambda * (lambda - 1)
      theta ^ 2 - (tau : ℂ) * theta + (K : ℂ) = 0)
    (hb : omega * (2 * sigma - 1) ≠ 0) :
    tau / 2 - (tau ^ 2 - 4 * K) / 4 =
      sigma ^ 2 - sigma - omega ^ 2 +
        (omega * (2 * sigma - 1)) ^ 2 := by
  let lambda : ℂ := (sigma : ℂ) + (omega : ℂ) * Complex.I
  let theta : ℂ := lambda * (lambda - 1)
  have hthetaRe : theta.re = sigma ^ 2 - sigma - omega ^ 2 := by
    simp [theta, lambda, Complex.mul_re]
    ring
  have hthetaIm : theta.im = omega * (2 * sigma - 1) := by
    simp [theta, lambda, Complex.mul_im]
    ring
  have hre := congrArg Complex.re hroot
  have him := congrArg Complex.im hroot
  have hreal :
      (sigma ^ 2 - sigma - omega ^ 2) ^ 2 -
          (omega * (2 * sigma - 1)) ^ 2 -
        tau * (sigma ^ 2 - sigma - omega ^ 2) + K = 0 := by
    change (theta ^ 2 - (tau : ℂ) * theta + (K : ℂ)).re = 0 at hre
    rw [Complex.add_re, Complex.sub_re, pow_two,
      Complex.mul_re, hthetaRe, hthetaIm] at hre
    rw [Complex.mul_re] at hre
    simp only [Complex.ofReal_re, Complex.ofReal_im, hthetaRe, hthetaIm,
      zero_mul, sub_zero] at hre
    norm_num at hre ⊢
    simpa only [pow_two] using hre
  have himag :
      2 * (sigma ^ 2 - sigma - omega ^ 2) *
          (omega * (2 * sigma - 1)) -
        tau * (omega * (2 * sigma - 1)) = 0 := by
    change (theta ^ 2 - (tau : ℂ) * theta + (K : ℂ)).im = 0 at him
    rw [Complex.add_im, Complex.sub_im, pow_two,
      Complex.mul_im, hthetaRe, hthetaIm] at him
    rw [Complex.mul_im] at him
    simp only [Complex.ofReal_re, Complex.ofReal_im, hthetaRe, hthetaIm,
      zero_mul, add_zero] at him
    norm_num at him ⊢
    ring_nf at him ⊢
    exact him
  exact hopfFunctional_eq_crossingExpression_of_realQuadraticRoot
    tau K sigma omega hreal himag hb

end

end ProofProject
