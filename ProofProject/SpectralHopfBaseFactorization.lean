module

public import ProofProject.SpectralGenericHopfKernel
public import ProofProject.CoprimeAevalDecomposition

@[expose] public section


/-!
# The generic source Hopf factorization at the selected parameter

The retained pure-imaginary frequency and the exact scalar characteristic
factorization determine the reduced theta coefficients.  This module turns
that identification into the five real factors needed by the local shooting
fixed-space argument, uniformly in the restart length.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 3000000

/-- A nonzero pure-imaginary root of the scalar expected characteristic
determines both reduced theta coefficients. -/
theorem scalarHopfExpectedCharpoly_coefficients_of_pureImaginaryRoot
    (r : ℕ) (thetaTrace thetaConstant omega : ℝ)
    (homega : omega ≠ 0)
    (hroot : ((scalarHopfExpectedCharpoly r thetaTrace thetaConstant).map
      Complex.ofRealHom).IsRoot ((omega : ℂ) * Complex.I)) :
    thetaTrace = -2 * omega ^ 2 ∧
      thetaConstant = omega ^ 2 * (1 + omega ^ 2) := by
  let z : ℂ := (omega : ℂ) * Complex.I
  let theta : ℂ := z * (z - 1)
  have hzsubOne : z - 1 ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [z] at hi
    exact homega hi
  have hzaddOne : z + 1 ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [z] at hi
    exact homega hi
  have hzsubTwo : z - 2 ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [z] at hi
    exact homega hi
  have hcommon :
      (z - 1) ^ (r - 3) * (z + 1) * (z - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hzsubOne) hzaddOne) hzsubTwo
  have hEval :
      ((z - 1) ^ (r - 3) * (z + 1) * (z - 2)) *
        (theta ^ 2 - (thetaTrace : ℂ) * theta +
          (thetaConstant : ℂ)) = 0 := by
    simpa [scalarHopfExpectedCharpoly, Polynomial.IsRoot, z, theta,
      mul_assoc] using hroot
  have hquadratic :
      theta ^ 2 - (thetaTrace : ℂ) * theta +
        (thetaConstant : ℂ) = 0 :=
    (mul_eq_zero.mp hEval).resolve_left hcommon
  have himag := congrArg Complex.im hquadratic
  have hreal := congrArg Complex.re hquadratic
  have htrace : thetaTrace = -2 * omega ^ 2 := by
    simp [theta, z, pow_two, Complex.mul_re, Complex.mul_im] at himag
    have hfactor : omega * (thetaTrace + 2 * omega ^ 2) = 0 := by
      nlinarith
    have hsum := (mul_eq_zero.mp hfactor).resolve_left homega
    linarith
  rw [htrace] at hreal
  simp [theta, z, pow_two, Complex.mul_re, Complex.mul_im] at hreal
  constructor
  · exact htrace
  · ring_nf at hreal ⊢
    nlinarith

/-- At the selected source parameter, the retained reduced coefficients
are the two values forced by the retained positive Hopf frequency. -/
theorem SpectralElevatableHopfConfiguration.hopfBase_reducedCoefficients
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    source.hopfCharacteristic.thetaTrace 0 =
        -2 * source.hopfFamily.linearData.frequency ^ 2 ∧
      source.hopfCharacteristic.thetaConstant 0 =
        source.hopfFamily.linearData.frequency ^ 2 *
          (1 + source.hopfFamily.linearData.frequency ^ 2) := by
  let A := source.hopfFamily.linearData.linearization
  let omega := source.hopfFamily.linearData.frequency
  have hchar : A.charpoly = scalarHopfExpectedCharpoly r
      (source.hopfCharacteristic.thetaTrace 0)
      (source.hopfCharacteristic.thetaConstant 0) := by
    calc
      A.charpoly =
          (source.hopfCharacteristic.linearization 0).charpoly := by
        rw [source.hopfCharacteristic.linearization_zero]
      _ = _ :=
        source.hopfCharacteristic.characteristic_eventuallyEq.self_of_nhds
  have hroot : ((A.map Complex.ofRealHom).charpoly).IsRoot
      ((omega : ℂ) * Complex.I) :=
    (source.hopfFamily.linearData.pureImaginaryRoots omega).2 (Or.inl rfl)
  have hrootExpected :
      ((scalarHopfExpectedCharpoly r
          (source.hopfCharacteristic.thetaTrace 0)
          (source.hopfCharacteristic.thetaConstant 0)).map
        Complex.ofRealHom).IsRoot ((omega : ℂ) * Complex.I) := by
    rw [Matrix.charpoly_map, hchar] at hroot
    exact hroot
  exact scalarHopfExpectedCharpoly_coefficients_of_pureImaginaryRoot
    r (source.hopfCharacteristic.thetaTrace 0)
      (source.hopfCharacteristic.thetaConstant 0) omega
      source.hopfFamily.linearData.frequency_pos.ne' hrootExpected

/-- The scalar expected characteristic at a pure Hopf point splits into
the pure and real-part-one Hopf quadratics. -/
theorem scalarHopfExpectedCharpoly_at_pureHopf
    (r : ℕ) (omega : ℝ) :
    scalarHopfExpectedCharpoly r (-2 * omega ^ 2)
        (omega ^ 2 * (1 + omega ^ 2)) =
      (X - C 1) ^ (r - 3) * (X + C 1) * (X - C 2) *
        ((X ^ 2 + C (omega ^ 2)) *
          ((X - C 1) ^ 2 + C (omega ^ 2))) := by
  unfold scalarHopfExpectedCharpoly
  simp only [map_add, map_mul, map_neg, map_pow, C_1, C_ofNat]
  ring

/-- Consequently the actual source state Jacobian has the uniform five
real-factor characteristic polynomial at its selected Hopf point. -/
theorem SpectralElevatableHopfConfiguration.hopfBase_charpoly_factorization
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    source.hopfFamily.linearData.linearization.charpoly =
      (X - C 1) ^ (r - 3) * (X + C 1) * (X - C 2) *
        ((X ^ 2 + C (source.hopfFamily.linearData.frequency ^ 2)) *
          ((X - C 1) ^ 2 +
            C (source.hopfFamily.linearData.frequency ^ 2))) := by
  have hchar : source.hopfFamily.linearData.linearization.charpoly =
      scalarHopfExpectedCharpoly r
        (source.hopfCharacteristic.thetaTrace 0)
        (source.hopfCharacteristic.thetaConstant 0) := by
    calc
      _ = (source.hopfCharacteristic.linearization 0).charpoly := by
        rw [source.hopfCharacteristic.linearization_zero]
      _ = _ :=
        source.hopfCharacteristic.characteristic_eventuallyEq.self_of_nhds
  obtain ⟨htrace, hconstant⟩ := source.hopfBase_reducedCoefficients
  rw [hchar, htrace, hconstant]
  exact scalarHopfExpectedCharpoly_at_pureHopf r
    source.hopfFamily.linearData.frequency

end

end ProofProject
