module

public import ProofProject.CoprimeAevalDecomposition
public import ProofProject.RestartFourHopfSpectrum

@[expose] public section


/-!
# Polynomial-kernel decomposition at the restart-four Hopf point

The five real spectral factors are pairwise separated at the certified
positive frequency.  Cayley--Hamilton therefore decomposes every state into
the `-1`, `1`, `2`, Hopf, and shifted-Hopf polynomial kernels.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The `-1` spectral factor. -/
def restartFourMinusOneFactor : Polynomial ℝ := X + C 1

/-- The `1` spectral factor. -/
def restartFourOneFactor : Polynomial ℝ := X - C 1

/-- The `2` spectral factor. -/
def restartFourTwoFactor : Polynomial ℝ := X - C 2

/-- The pure Hopf factor. -/
def restartFourHopfFactor (omega : ℝ) : Polynomial ℝ :=
  X ^ 2 + C (omega ^ 2)

/-- The Hopf factor shifted by real part one. -/
def restartFourShiftedHopfFactor (omega : ℝ) : Polynomial ℝ :=
  (X - C 1) ^ 2 + C (omega ^ 2)

/-- Product of all factors after the `-1` factor. -/
def restartFourAfterMinusFactor (omega : ℝ) : Polynomial ℝ :=
  restartFourOneFactor *
    (restartFourTwoFactor *
      (restartFourHopfFactor omega * restartFourShiftedHopfFactor omega))

/-- Product of all factors after the `1` factor. -/
def restartFourAfterOneFactor (omega : ℝ) : Polynomial ℝ :=
  restartFourTwoFactor *
    (restartFourHopfFactor omega * restartFourShiftedHopfFactor omega)

/-- Product of the two quadratic factors. -/
def restartFourQuadraticFactors (omega : ℝ) : Polynomial ℝ :=
  restartFourHopfFactor omega * restartFourShiftedHopfFactor omega

theorem restartFourMinusOneFactor_coprime_afterMinus
    (omega : ℝ) :
    IsCoprime restartFourMinusOneFactor (restartFourAfterMinusFactor omega) := by
  have heval : (restartFourAfterMinusFactor omega).eval (-1) ≠ 0 := by
    have heq : (restartFourAfterMinusFactor omega).eval (-1) =
        6 * (1 + omega ^ 2) * (4 + omega ^ 2) := by
      simp [restartFourAfterMinusFactor, restartFourOneFactor,
        restartFourTwoFactor, restartFourHopfFactor,
        restartFourShiftedHopfFactor]
      ring
    rw [heq]
    positivity
  have h := isCoprime_X_sub_C_of_eval_ne_zero
    (-1 : ℝ) (restartFourAfterMinusFactor omega) heval
  simpa [restartFourMinusOneFactor] using h

theorem restartFourOneFactor_coprime_afterOne
    (omega : ℝ) (homega : omega ≠ 0) :
    IsCoprime restartFourOneFactor (restartFourAfterOneFactor omega) := by
  have heval : (restartFourAfterOneFactor omega).eval 1 ≠ 0 := by
    have heq : (restartFourAfterOneFactor omega).eval 1 =
        -(1 + omega ^ 2) * omega ^ 2 := by
      simp [restartFourAfterOneFactor, restartFourTwoFactor,
        restartFourHopfFactor, restartFourShiftedHopfFactor]
      ring
    rw [heq]
    exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) (pow_ne_zero 2 homega)
  exact isCoprime_X_sub_C_of_eval_ne_zero
    (1 : ℝ) (restartFourAfterOneFactor omega) heval

theorem restartFourTwoFactor_coprime_quadratics
    (omega : ℝ) :
    IsCoprime restartFourTwoFactor (restartFourQuadraticFactors omega) := by
  have heval : (restartFourQuadraticFactors omega).eval 2 ≠ 0 := by
    have heq : (restartFourQuadraticFactors omega).eval 2 =
        (4 + omega ^ 2) * (1 + omega ^ 2) := by
      simp [restartFourQuadraticFactors, restartFourHopfFactor,
        restartFourShiftedHopfFactor]
      ring
    rw [heq]
    positivity
  exact isCoprime_X_sub_C_of_eval_ne_zero
    (2 : ℝ) (restartFourQuadraticFactors omega) heval

theorem restartFourHopfFactor_coprime_shiftedHopfFactor
    (omega : ℝ) :
    IsCoprime (restartFourHopfFactor omega)
      (restartFourShiftedHopfFactor omega) := by
  let D : ℝ := 1 + 4 * omega ^ 2
  have hD : D ≠ 0 := by
    dsimp [D]
    positivity
  let B : Polynomial ℝ := C (1 / D) * (C 2 * X + C 1)
  let A : Polynomial ℝ := C (4 / D) - B
  refine ⟨A, B, ?_⟩
  have hscalar : (4 / D) * omega ^ 2 + 1 / D = 1 := by
    field_simp [D, hD]
    ring
  calc
    A * restartFourHopfFactor omega + B * restartFourShiftedHopfFactor omega =
        C ((4 / D) * omega ^ 2 + 1 / D) := by
      unfold restartFourHopfFactor restartFourShiftedHopfFactor
      dsimp [A, B]
      ring_nf
      ext n
      simp [mul_assoc, coeff_C_mul, coeff_mul_C]
      ring
    _ = C 1 := by rw [hscalar]
    _ = 1 := C_1

/-- Cayley--Hamilton decomposition into the five certified real spectral
kernels. -/
theorem restartFour_exists_five_kernel_decomposition
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : Fin 7 → ℝ) :
    let A := (restartFourScalarJacobian d d.qStar).toLin'
    ∃ xMinus xOne xTwo xHopf xShift : Fin 7 → ℝ,
      x = xMinus + xOne + xTwo + xHopf + xShift ∧
      aeval A restartFourMinusOneFactor xMinus = 0 ∧
      aeval A restartFourOneFactor xOne = 0 ∧
      aeval A restartFourTwoFactor xTwo = 0 ∧
      aeval A (restartFourHopfFactor d.omegaStar) xHopf = 0 ∧
      aeval A (restartFourShiftedHopfFactor d.omegaStar) xShift = 0 := by
  dsimp
  let A := (restartFourScalarJacobian d d.qStar).toLin'
  have hchar : A.charpoly =
      restartFourMinusOneFactor * restartFourAfterMinusFactor d.omegaStar := by
    rw [Matrix.charpoly_toLin', restartFourScalarJacobian_charpoly_at_hopf hd]
    unfold restartFourMinusOneFactor restartFourAfterMinusFactor
    unfold restartFourOneFactor restartFourTwoFactor restartFourHopfFactor
    unfold restartFourShiftedHopfFactor
    ring
  have hkill :
      aeval A (restartFourMinusOneFactor *
        restartFourAfterMinusFactor d.omegaStar) x = 0 := by
    rw [← hchar, LinearMap.aeval_self_charpoly]
    rfl
  obtain ⟨xMinus, xAfterMinus, hx, hxMinus, hxAfterMinus⟩ :=
    exists_coprime_aeval_decomposition A
      (restartFourMinusOneFactor_coprime_afterMinus d.omegaStar) hkill
  have hAfterMinusEq : restartFourAfterMinusFactor d.omegaStar =
      restartFourOneFactor * restartFourAfterOneFactor d.omegaStar := by
    rfl
  rw [hAfterMinusEq] at hxAfterMinus
  obtain ⟨xOne, xAfterOne, hxRest, hxOne, hxAfterOne⟩ :=
    exists_coprime_aeval_decomposition A
      (restartFourOneFactor_coprime_afterOne d.omegaStar
        (ne_of_gt (restartFourOmegaStar_pos hd))) hxAfterMinus
  have hAfterOneEq : restartFourAfterOneFactor d.omegaStar =
      restartFourTwoFactor * restartFourQuadraticFactors d.omegaStar := by
    rfl
  rw [hAfterOneEq] at hxAfterOne
  obtain ⟨xTwo, xQuadratic, hxRest2, hxTwo, hxQuadratic⟩ :=
    exists_coprime_aeval_decomposition A
      (restartFourTwoFactor_coprime_quadratics d.omegaStar) hxAfterOne
  obtain ⟨xHopf, xShift, hxRest3, hxHopf, hxShift⟩ :=
    exists_coprime_aeval_decomposition A
      (restartFourHopfFactor_coprime_shiftedHopfFactor d.omegaStar) hxQuadratic
  refine ⟨xMinus, xOne, xTwo, xHopf, xShift, ?_, hxMinus, hxOne,
    hxTwo, hxHopf, hxShift⟩
  rw [hx, hxRest, hxRest2, hxRest3]
  module

end

end ProofProject
