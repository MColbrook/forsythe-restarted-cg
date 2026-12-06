module

public import ProofProject.RestartFourHopfSpectrum

@[expose] public section


/-!
# Imaginary-axis isolation at the restart-four Hopf point

The exact characteristic factorization identifies the certified Hopf pair as
the complete imaginary-axis spectrum.  Keeping this algebra separate avoids
re-elaborating the much larger certificate assembly while refining the
spectral interface used by the analytic reduction.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The certified Hopf pair is the complete imaginary-axis spectrum of the
scalar Jacobian. -/
theorem restartFourScalarJacobian_pureImaginary_roots
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (eta : ℝ) :
    Polynomial.IsRoot
        (((restartFourScalarJacobian d d.qStar).map Complex.ofRealHom).charpoly)
        ((eta : ℂ) * Complex.I) ↔
      eta = d.omegaStar ∨ eta = -d.omegaStar := by
  have homega := restartFourOmegaStar_pos hd
  rw [Matrix.charpoly_map, restartFourScalarJacobian_charpoly_at_hopf hd]
  simp [Polynomial.IsRoot]
  constructor
  · rintro (((hnegOne | hposOne) | htwo) | hquad | hshift)
    · have hre := congrArg Complex.re hnegOne
      norm_num at hre
    · have hre := congrArg Complex.re hposOne
      norm_num at hre
    · have hre := congrArg Complex.re htwo
      norm_num at hre
    · have hquadForm :
          ((eta : ℂ) * Complex.I) ^ 2 + (d.omegaStar : ℂ) ^ 2 =
            ((d.omegaStar ^ 2 - eta ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [Complex.mul_re, Complex.mul_im, pow_two]
          ring
        · simp [Complex.mul_re, Complex.mul_im, pow_two]
      rw [hquadForm] at hquad
      have hre : d.omegaStar ^ 2 - eta ^ 2 = 0 := by
        exact_mod_cast hquad
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (by nlinarith : eta ^ 2 = d.omegaStar ^ 2) with h | h
      · exact Or.inl h
      · exact Or.inr h
    · have him0 :
          (((eta : ℂ) * Complex.I - 1) ^ 2 +
              (d.omegaStar : ℂ) ^ 2).im = 0 := by
        simpa using congrArg Complex.im hshift
      have himForm :
          (((eta : ℂ) * Complex.I - 1) ^ 2 +
              (d.omegaStar : ℂ) ^ 2).im = -2 * eta := by
        simp [Complex.mul_re, Complex.mul_im, pow_two]
        ring
      rw [himForm] at him0
      have heta : eta = 0 := by linarith
      subst eta
      have hre : 1 + d.omegaStar ^ 2 = 0 := by
        have hre0 := congrArg Complex.re hshift
        simpa [Complex.mul_re, Complex.mul_im, pow_two] using hre0
      nlinarith [sq_nonneg d.omegaStar]
  · rintro (rfl | rfl)
    · right
      left
      rw [mul_pow]
      simp [show Complex.I ^ 2 = (-1 : ℂ) by
        simpa [pow_two] using Complex.I_mul_I]
    · right
      left
      rw [mul_pow]
      simp [show Complex.I ^ 2 = (-1 : ℂ) by
        simpa [pow_two] using Complex.I_mul_I]

end

end ProofProject
