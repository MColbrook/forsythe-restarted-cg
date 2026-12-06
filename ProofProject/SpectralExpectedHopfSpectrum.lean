module

public import ProofProject.SpectralHopfBaseFactorization
public import ProofProject.RealComplexEigenpair

@[expose] public section


/-!
# Spectral data intrinsic to the scalar expected Hopf characteristic

The displaced degree-elevation point records the reduced theta
discriminant and Hopf functional directly.  This file turns those two
relations into the positive Hopf frequency and the standard factorized
coefficients, independently of the restart length.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The positive frequency selected by a reduced theta pair on the Hopf
surface. -/
def scalarHopfFrequencyFromTheta (thetaTrace : ℝ) : ℝ :=
  Real.sqrt (-thetaTrace / 2)

/-- A negative reduced discriminant together with vanishing of the actual
Hopf functional forces the usual positive-frequency theta coefficients. -/
theorem scalarHopfFrequencyFromTheta_spec
    {thetaTrace thetaConstant : ℝ}
    (hdisc :
      scalarHopfThetaDiscriminant thetaTrace thetaConstant < 0)
    (hzero :
      scalarHopfFunctionalFromTheta thetaTrace thetaConstant = 0) :
    0 < scalarHopfFrequencyFromTheta thetaTrace ∧
      thetaTrace =
        -2 * scalarHopfFrequencyFromTheta thetaTrace ^ 2 ∧
      thetaConstant =
        scalarHopfFrequencyFromTheta thetaTrace ^ 2 *
          (1 + scalarHopfFrequencyFromTheta thetaTrace ^ 2) := by
  unfold scalarHopfThetaDiscriminant at hdisc
  unfold scalarHopfFunctionalFromTheta scalarHopfThetaDiscriminant at hzero
  have htrace : thetaTrace < 0 := by
    nlinarith
  have harg : 0 < -thetaTrace / 2 := by
    linarith
  have homega : 0 < scalarHopfFrequencyFromTheta thetaTrace := by
    exact Real.sqrt_pos.2 harg
  have homegaSq : scalarHopfFrequencyFromTheta thetaTrace ^ 2 =
      -thetaTrace / 2 := by
    exact Real.sq_sqrt harg.le
  have htraceEq : thetaTrace =
      -2 * scalarHopfFrequencyFromTheta thetaTrace ^ 2 := by
    rw [homegaSq]
    ring
  refine ⟨homega, htraceEq, ?_⟩
  nlinarith [homegaSq]

/-- At the standard theta coefficients, the scalar expected polynomial has
no imaginary-axis roots except the positive and negative Hopf pair. -/
theorem scalarHopfExpectedCharpoly_pureImaginary_roots
    (r : ℕ) {omega : ℝ} (homega : 0 < omega) (eta : ℝ) :
    Polynomial.IsRoot
        ((scalarHopfExpectedCharpoly r (-2 * omega ^ 2)
          (omega ^ 2 * (1 + omega ^ 2))).map Complex.ofRealHom)
        ((eta : ℂ) * Complex.I) ↔
      eta = omega ∨ eta = -omega := by
  rw [scalarHopfExpectedCharpoly_at_pureHopf]
  simp [Polynomial.IsRoot]
  constructor
  · rintro (((hposOne | hnegOne) | htwo) | hquad | hshift)
    · have hre := congrArg Complex.re hposOne.1
      norm_num at hre
    · have hre := congrArg Complex.re hnegOne
      norm_num at hre
    · have hre := congrArg Complex.re htwo
      norm_num at hre
    · have hquadForm :
          ((eta : ℂ) * Complex.I) ^ 2 + (omega : ℂ) ^ 2 =
            ((omega ^ 2 - eta ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [Complex.mul_re, Complex.mul_im, pow_two]
          ring
        · simp [Complex.mul_re, Complex.mul_im, pow_two]
      rw [hquadForm] at hquad
      have hre : omega ^ 2 - eta ^ 2 = 0 := by
        exact_mod_cast hquad
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (by nlinarith : eta ^ 2 = omega ^ 2) with h | h
      · exact Or.inl h
      · exact Or.inr h
    · have him0 :
          (((eta : ℂ) * Complex.I - 1) ^ 2 +
              (omega : ℂ) ^ 2).im = 0 := by
        simpa using congrArg Complex.im hshift
      have himForm :
          (((eta : ℂ) * Complex.I - 1) ^ 2 +
              (omega : ℂ) ^ 2).im = -2 * eta := by
        simp [Complex.mul_re, Complex.mul_im, pow_two]
        ring
      rw [himForm] at him0
      have heta : eta = 0 := by linarith
      subst eta
      have hre : 1 + omega ^ 2 = 0 := by
        have hre0 := congrArg Complex.re hshift
        simpa [Complex.mul_re, Complex.mul_im, pow_two] using hre0
      nlinarith [sq_nonneg omega]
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

/-- The positive imaginary root of the arbitrary-restart expected
characteristic polynomial is algebraically simple. -/
theorem scalarHopfExpectedCharpoly_hopfRoot_derivative_ne_zero
    (r : ℕ) {omega : ℝ} (homega : 0 < omega) :
    Polynomial.eval ((omega : ℂ) * Complex.I)
      (derivative
        ((scalarHopfExpectedCharpoly r (-2 * omega ^ 2)
          (omega ^ 2 * (1 + omega ^ 2))).map Complex.ofRealHom)) ≠ 0 := by
  let z : ℂ := (omega : ℂ) * Complex.I
  have hquad : z ^ 2 + (omega : ℂ) ^ 2 = 0 := by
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
      (z - 1) ^ 2 + (omega : ℂ) ^ 2 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have him' : -2 * omega = 0 := by
      simpa [z, Complex.mul_re, Complex.mul_im, pow_two] using him
    linarith
  have hformula :
      Polynomial.eval z
          (derivative
            ((scalarHopfExpectedCharpoly r (-2 * omega ^ 2)
              (omega ^ 2 * (1 + omega ^ 2))).map Complex.ofRealHom)) =
        (z - 1) ^ (r - 3) * (z + 1) * (z - 2) *
          (2 * z * ((z - 1) ^ 2 + (omega : ℂ) ^ 2)) := by
    rw [scalarHopfExpectedCharpoly_at_pureHopf]
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow, hquad]
  change Polynomial.eval z
      (derivative
        ((scalarHopfExpectedCharpoly r (-2 * omega ^ 2)
          (omega ^ 2 * (1 + omega ^ 2))).map Complex.ofRealHom)) ≠ 0
  rw [hformula]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ hzMinusOne) hzPlus) hzMinusTwo)
    (mul_ne_zero (mul_ne_zero (by norm_num) hz) hshift)

/-- Package the expected characteristic together with one constructed physical-coordinate-visible real Hopf pair. This is the
convenient constructor when the block algebra supplies a particular
pair rather than a visibility statement for every possible pair. -/
def visibleTransverseHopfLinearDataOfExpectedCharpolyAndPair
    {r : ℕ} (A : Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ)
    (thetaTrace thetaConstant : ℝ)
    (hchar : A.charpoly =
      scalarHopfExpectedCharpoly r thetaTrace thetaConstant)
    (hdisc :
      scalarHopfThetaDiscriminant thetaTrace thetaConstant < 0)
    (hzero :
      scalarHopfFunctionalFromTheta thetaTrace thetaConstant = 0)
    (visibleIndex : Fin (r + 3))
    (u v : Fin (r + 3) → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : A.mulVec u =
      (-scalarHopfFrequencyFromTheta thetaTrace) • v)
    (hv : A.mulVec v =
      scalarHopfFrequencyFromTheta thetaTrace • u)
    (hvisible : u visibleIndex ≠ 0 ∨ v visibleIndex ≠ 0)
    (crossingSpeed : ℝ) (hcrossing : crossingSpeed ≠ 0) :
    VisibleTransverseHopfLinearData (r + 3) := by
  let omega := scalarHopfFrequencyFromTheta thetaTrace
  obtain ⟨homega, htrace, hconstant⟩ :=
    scalarHopfFrequencyFromTheta_spec hdisc hzero
  refine
    { linearization := A
      frequency := omega
      visibleIndex := visibleIndex
      frequency_pos := homega
      pureImaginaryRoots := ?_
      positiveRootSimple := ?_
      realPairVisible := ⟨u, v, hnonzero, hu, hv, hvisible⟩
      crossingSpeed := crossingSpeed
      crossing_ne_zero := hcrossing }
  · intro eta
    rw [Matrix.charpoly_map, hchar, htrace, hconstant]
    exact scalarHopfExpectedCharpoly_pureImaginary_roots r homega eta
  · rw [Matrix.charpoly_map, hchar, htrace, hconstant]
    exact scalarHopfExpectedCharpoly_hopfRoot_derivative_ne_zero r homega

/-- Package the spectral consequences of the expected scalar
characteristic as `VisibleTransverseHopfLinearData`.  Visibility is retained
as the necessary physical-coordinate hypothesis: it cannot follow from a
characteristic polynomial alone. -/
def visibleTransverseHopfLinearDataOfExpectedCharpoly
    {r : ℕ} (A : Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ)
    (thetaTrace thetaConstant : ℝ)
    (hchar : A.charpoly =
      scalarHopfExpectedCharpoly r thetaTrace thetaConstant)
    (hdisc :
      scalarHopfThetaDiscriminant thetaTrace thetaConstant < 0)
    (hzero :
      scalarHopfFunctionalFromTheta thetaTrace thetaConstant = 0)
    (visibleIndex : Fin (r + 3))
    (hvisible : ∀ u v : Fin (r + 3) → ℝ,
      (u ≠ 0 ∨ v ≠ 0) →
      A.mulVec u =
        (-scalarHopfFrequencyFromTheta thetaTrace) • v →
      A.mulVec v =
        scalarHopfFrequencyFromTheta thetaTrace • u →
      u visibleIndex ≠ 0 ∨ v visibleIndex ≠ 0)
    (crossingSpeed : ℝ) (hcrossing : crossingSpeed ≠ 0) :
    VisibleTransverseHopfLinearData (r + 3) := by
  let omega := scalarHopfFrequencyFromTheta thetaTrace
  obtain ⟨homega, htrace, hconstant⟩ :=
    scalarHopfFrequencyFromTheta_spec hdisc hzero
  have himaginary (eta : ℝ) :
      Polynomial.IsRoot ((A.map Complex.ofRealHom).charpoly)
          ((eta : ℂ) * Complex.I) ↔
        eta = omega ∨ eta = -omega := by
    rw [Matrix.charpoly_map, hchar, htrace, hconstant]
    exact scalarHopfExpectedCharpoly_pureImaginary_roots r homega eta
  have hsimple :
      Polynomial.eval ((omega : ℂ) * Complex.I)
        (derivative ((A.map Complex.ofRealHom).charpoly)) ≠ 0 := by
    rw [Matrix.charpoly_map, hchar, htrace, hconstant]
    exact scalarHopfExpectedCharpoly_hopfRoot_derivative_ne_zero r homega
  have hroot :
      ((A.map Complex.ofRealHom).charpoly).IsRoot
        ((omega : ℂ) * Complex.I) :=
    (himaginary omega).2 (Or.inl rfl)
  have hpair :=
    exists_real_hopf_eigenpair_of_complex_charpoly_root A omega hroot
  let u := Classical.choose hpair
  have hvExists := Classical.choose_spec hpair
  let v := Classical.choose hvExists
  have hpairData := Classical.choose_spec hvExists
  refine
    { linearization := A
      frequency := omega
      visibleIndex := visibleIndex
      frequency_pos := homega
      pureImaginaryRoots := himaginary
      positiveRootSimple := hsimple
      realPairVisible := ?_
      crossingSpeed := crossingSpeed
      crossing_ne_zero := hcrossing }
  exact ⟨u, v, hpairData.1, hpairData.2.1, hpairData.2.2,
    hvisible u v hpairData.1 hpairData.2.1 hpairData.2.2⟩

end

end ProofProject
