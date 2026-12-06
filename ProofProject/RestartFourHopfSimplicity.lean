module

public import ProofProject.RestartFourHopfIsolation

@[expose] public section


/-!
# Simplicity of the restart-four Hopf pair
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The positive-frequency characteristic root is algebraically simple. -/
theorem restartFourScalarJacobian_hopfRoot_derivative_ne_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    Polynomial.eval ((d.omegaStar : ℂ) * Complex.I)
      (derivative
        (((restartFourScalarJacobian d d.qStar).map Complex.ofRealHom).charpoly))
        ≠ 0 := by
  have homega := restartFourOmegaStar_pos hd
  let z : ℂ := (d.omegaStar : ℂ) * Complex.I
  have hquad : z ^ 2 + (d.omegaStar : ℂ) ^ 2 = 0 := by
    dsimp [z]
    rw [mul_pow]
    simp [show Complex.I ^ 2 = (-1 : ℂ) by
      simpa [pow_two] using Complex.I_mul_I]
  have hzPlus : z + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num [z] at hre
  have hzMinusOne : z - 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num [z] at hre
  have hzMinusTwo : z - 2 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num [z] at hre
  have hz : z ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [z] at him
    linarith
  have hshift :
      (z - 1) ^ 2 + (d.omegaStar : ℂ) ^ 2 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have him' : -2 * d.omegaStar = 0 := by
      simpa [z, Complex.mul_re, Complex.mul_im, pow_two] using him
    linarith
  have hformula :
      Polynomial.eval z
          (derivative
            (((restartFourScalarJacobian d d.qStar).map
              Complex.ofRealHom).charpoly)) =
        (z + 1) * (z - 1) * (z - 2) *
          (2 * z * ((z - 1) ^ 2 + (d.omegaStar : ℂ) ^ 2)) := by
    rw [Matrix.charpoly_map, restartFourScalarJacobian_charpoly_at_hopf hd]
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow, hquad]
  change Polynomial.eval z
      (derivative
        (((restartFourScalarJacobian d d.qStar).map Complex.ofRealHom).charpoly))
      ≠ 0
  rw [hformula]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero hzPlus hzMinusOne) hzMinusTwo)
    (mul_ne_zero (mul_ne_zero (by norm_num) hz) hshift)

end

end ProofProject
