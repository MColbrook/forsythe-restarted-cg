module

public import ProofProject.RestartFourSpectralKernelDecomposition
public import ProofProject.FullStepReturnHopfFixed
public import ProofProject.CenteredAnalyticHopfFamily

@[expose] public section


/-!
# The fixed space of the certified restart-four full-period return

The full-period return derivative acts by the exact exponential multipliers
on the four non-Hopf spectral summands and as the identity on the pure Hopf
summand.  Coprime polynomial-kernel decomposition then identifies its fixed
space exactly.
-/

namespace ProofProject

noncomputable section

open Polynomial

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- Evaluation of a real linear spectral factor on a vector. -/
theorem aeval_X_sub_C_apply
    (A : Module.End ℝ E) (c : ℝ) (x : E) :
    aeval A (X - C c) x = A x - c • x := by
  simp

/-- Evaluation of the pure quadratic Hopf factor on a vector. -/
theorem aeval_hopfQuadratic_apply
    (A : Module.End ℝ E) (omega : ℝ) (x : E) :
    aeval A (X ^ 2 + C (omega ^ 2)) x =
      A (A x) + omega ^ 2 • x := by
  simp [pow_two]
  rw [smul_smul]

/-- Evaluation of the shifted quadratic Hopf factor on a vector. -/
theorem aeval_shiftedHopfQuadratic_apply
    (A : Module.End ℝ E) (omega : ℝ) (x : E) :
    aeval A ((X - C 1) ^ 2 + C (omega ^ 2)) x =
      (A (A x - x) - (A x - x)) + omega ^ 2 • x := by
  simp [pow_two]
  module

/-- Exact full-return action on a real eigenvector. -/
theorem fullStepReturnLinearization_eigenvector
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (T c : ℝ) (v : E)
    (hv : fderiv ℝ (fun x : E ↦ G (0, x)) 0 v = c • v) :
    fullStepReturnLinearization G hG hzero T v =
      Real.exp (T * c) • v := by
  let A : E →L[ℝ] E := fderiv ℝ (fun x : E ↦ G (0, x)) 0
  calc
    fullStepReturnLinearization G hG hzero T v =
        shortStepEndpointEvaluation (linearEigenmodeUnitTimeCurve T c v) := by
      apply fullStepReturnLinearization_apply_eq_endpoint_of_linearPicard
        G hG hzero T v (linearEigenmodeUnitTimeCurve T c v)
      exact linearEigenmodeUnitTimeCurve_linearPicard A T c v
        (by simpa only [A] using hv)
    _ = Real.exp (T * c) • v :=
      linearEigenmodeUnitTimeCurve_endpoint T c v

/-- Exact full-return action on the second vector of a shifted Hopf pair. -/
theorem fullStepReturnLinearization_shiftedHopf_second
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0)
    (u v : E) (omega : ℝ) (homega : 0 < omega)
    (hu : fderiv ℝ (fun x : E ↦ G (0, x)) 0 u =
      u - omega • v)
    (hv : fderiv ℝ (fun x : E ↦ G (0, x)) 0 v =
      omega • u + v) :
    fullStepReturnLinearization G hG hzero (hopfBasePeriod omega) v =
      Real.exp (hopfBasePeriod omega) • v := by
  let A : E →L[ℝ] E := fderiv ℝ (fun x : E ↦ G (0, x)) 0
  calc
    fullStepReturnLinearization G hG hzero (hopfBasePeriod omega) v =
        shortStepEndpointEvaluation
          (shiftedHopfUnitTimeCurve (hopfBasePeriod omega) omega u v) := by
      apply fullStepReturnLinearization_apply_eq_endpoint_of_linearPicard
        G hG hzero (hopfBasePeriod omega) v
          (shiftedHopfUnitTimeCurve (hopfBasePeriod omega) omega u v)
      exact shiftedHopfUnitTimeCurve_linearPicard
        A (hopfBasePeriod omega) omega u v
        (by simpa only [A] using hu) (by simpa only [A] using hv)
    _ = Real.exp (hopfBasePeriod omega) • v :=
      shiftedHopfUnitTimeCurve_endpoint_basePeriod omega homega u v

/-- A vector in the pure quadratic Hopf kernel is fixed by the full-period
return. -/
theorem fullStepReturnLinearization_eq_self_of_hopfQuadratic
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (omega : ℝ) (homega : 0 < omega)
    (A : Module.End ℝ E)
    (hA : fderiv ℝ (fun x : E ↦ G (0, x)) 0 =
      (Module.End.toContinuousLinearMap E) A)
    (v : E) (hv : aeval A (X ^ 2 + C (omega ^ 2)) v = 0) :
    fullStepReturnLinearization G hG hzero (hopfBasePeriod omega) v = v := by
  let u : E := (omega⁻¹) • A v
  have homega0 : omega ≠ 0 := ne_of_gt homega
  have hvPair : A v = omega • u := by
    dsimp [u]
    rw [smul_smul]
    field_simp
    simp
  have hquad : A (A v) + omega ^ 2 • v = 0 := by
    simpa only [aeval_hopfQuadratic_apply] using hv
  have huPair : A u = -(omega • v) := by
    dsimp [u]
    rw [map_smul]
    have hAA : A (A v) = -(omega ^ 2 • v) := by
      exact eq_neg_of_add_eq_zero_left hquad
    rw [hAA, smul_neg, smul_smul]
    field_simp
  apply fullStepReturnLinearization_hopf_second
    G hG hzero u v omega homega
  · rw [hA]
    exact huPair
  · rw [hA]
    exact hvPair

/-- A vector in the shifted quadratic kernel is multiplied by `exp T` by
the full-period return. -/
theorem fullStepReturnLinearization_eq_exp_smul_of_shiftedHopfQuadratic
    (G : ℝ × E → E) (hG : ContDiff ℝ 2 G)
    (hzero : G (0, 0) = 0) (omega : ℝ) (homega : 0 < omega)
    (A : Module.End ℝ E)
    (hA : fderiv ℝ (fun x : E ↦ G (0, x)) 0 =
      (Module.End.toContinuousLinearMap E) A)
    (v : E) (hv : aeval A ((X - C 1) ^ 2 + C (omega ^ 2)) v = 0) :
    fullStepReturnLinearization G hG hzero (hopfBasePeriod omega) v =
      Real.exp (hopfBasePeriod omega) • v := by
  let u : E := omega⁻¹ • (A v - v)
  have homega0 : omega ≠ 0 := ne_of_gt homega
  have hvPair : A v = omega • u + v := by
    dsimp [u]
    rw [smul_smul]
    field_simp
    module
  have hquad :
      (A (A v - v) - (A v - v)) + omega ^ 2 • v = 0 := by
    simpa only [aeval_shiftedHopfQuadratic_apply] using hv
  have huPair : A u = u - omega • v := by
    dsimp [u]
    rw [map_smul]
    have hB : A (A v - v) - (A v - v) = -(omega ^ 2 • v) := by
      exact eq_neg_of_add_eq_zero_left hquad
    have hAB : A (A v - v) = (A v - v) - omega ^ 2 • v := by
      calc
        A (A v - v) = (A (A v - v) - (A v - v)) + (A v - v) := by abel
        _ = -(omega ^ 2 • v) + (A v - v) := by rw [hB]
        _ = (A v - v) - omega ^ 2 • v := by abel
    rw [hAB, smul_sub, smul_smul]
    field_simp
  apply fullStepReturnLinearization_shiftedHopf_second
    G hG hzero u v omega homega
  · rw [hA]
    exact huPair
  · rw [hA]
    exact hvPair

/-! ## The certified restart-four fixed space -/

/-- The global centered representative attached to a certified restart-four
Hopf datum. -/
def restartFourCertifiedCenteredField
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ℝ × (Fin 7 → ℝ) → (Fin 7 → ℝ) :=
  globalCenteredAnalyticHopfField
    (restartFourAnalyticVisibleHopfFamilySeed d hd)

/-- The exact full-period return derivative at the certified restart-four
Hopf point. -/
def restartFourCertifiedFullReturn
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) :=
  fullStepReturnLinearization
    (restartFourCertifiedCenteredField d hd)
    ((globalCenteredAnalyticHopfField_contDiff
      (restartFourAnalyticVisibleHopfFamilySeed d hd)).of_le (by norm_num))
    (by simp [restartFourCertifiedCenteredField])
    (hopfBasePeriod d.omegaStar)

/-- The state derivative of the certified centered representative is the
matrix endomorphism used in the factorized characteristic polynomial. -/
theorem restartFourCertifiedCenteredField_state_fderiv
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    fderiv ℝ
        (fun x : Fin 7 → ℝ ↦ restartFourCertifiedCenteredField d hd (0, x)) 0 =
      (Module.End.toContinuousLinearMap (Fin 7 → ℝ))
        (restartFourScalarJacobian d d.qStar).toLin' := by
  let seed := restartFourAnalyticVisibleHopfFamilySeed d hd
  have hstate := globalCenteredAnalyticHopfField_hasFDerivAt_state seed
  have hstateEq :
      fderiv ℝ
          (fun x : Fin 7 → ℝ ↦ globalCenteredAnalyticHopfField seed (0, x)) 0 =
        (((seed.linearData.linearization).toLin').toContinuousLinearMap) :=
    hstate.fderiv
  have hlin : seed.linearData.linearization =
      restartFourScalarJacobian d d.qStar := by
    rfl
  rw [hlin] at hstateEq
  have hcontinuous :
      LinearMap.toContinuousLinearMap
          (restartFourScalarJacobian d d.qStar).toLin' =
        (Module.End.toContinuousLinearMap (Fin 7 → ℝ))
          (restartFourScalarJacobian d d.qStar).toLin' := by
    ext y
    rfl
  change fderiv ℝ
      (fun x : Fin 7 → ℝ ↦ globalCenteredAnalyticHopfField seed (0, x)) 0 = _
  rw [← hcontinuous]
  exact hstateEq

/-- The fixed space of the certified full-period return derivative is
exactly the real kernel of the pure Hopf quadratic factor. -/
theorem restartFourCertifiedFullReturn_fixed_iff_hopfKernel
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (x : Fin 7 → ℝ) :
    restartFourCertifiedFullReturn d hd x = x ↔
      aeval (restartFourScalarJacobian d d.qStar).toLin'
        (restartFourHopfFactor d.omegaStar) x = 0 := by
  let G := restartFourCertifiedCenteredField d hd
  let hG : ContDiff ℝ 2 G :=
    (globalCenteredAnalyticHopfField_contDiff
      (restartFourAnalyticVisibleHopfFamilySeed d hd)).of_le (by norm_num)
  let hzero : G (0, 0) = 0 := by simp [G, restartFourCertifiedCenteredField]
  let T := hopfBasePeriod d.omegaStar
  let A : Module.End ℝ (Fin 7 → ℝ) :=
    (restartFourScalarJacobian d d.qStar).toLin'
  let R : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) :=
    fullStepReturnLinearization G hG hzero T
  have homega : 0 < d.omegaStar := restartFourOmegaStar_pos hd
  have hA : fderiv ℝ (fun y : Fin 7 → ℝ ↦ G (0, y)) 0 =
      (Module.End.toContinuousLinearMap (Fin 7 → ℝ)) A := by
    simpa only [G, A] using restartFourCertifiedCenteredField_state_fderiv hd
  have hR : R = restartFourCertifiedFullReturn d hd := by
    rfl
  constructor
  · intro hfix
    obtain ⟨xMinus, xOne, xTwo, xHopf, xShift, hxDecomp,
        hxMinus, hxOne, hxTwo, hxHopf, hxShift⟩ :=
      restartFour_exists_five_kernel_decomposition hd x
    change aeval A restartFourMinusOneFactor xMinus = 0 at hxMinus
    change aeval A restartFourOneFactor xOne = 0 at hxOne
    change aeval A restartFourTwoFactor xTwo = 0 at hxTwo
    change aeval A (restartFourHopfFactor d.omegaStar) xHopf = 0 at hxHopf
    change aeval A (restartFourShiftedHopfFactor d.omegaStar) xShift = 0 at hxShift
    have hMinusFactor : restartFourMinusOneFactor = X - C (-1 : ℝ) := by
      simp [restartFourMinusOneFactor]
    have hAMinus : A xMinus = (-1 : ℝ) • xMinus := by
      rw [hMinusFactor] at hxMinus
      rw [aeval_X_sub_C_apply] at hxMinus
      exact sub_eq_zero.mp hxMinus
    have hAOne : A xOne = (1 : ℝ) • xOne := by
      unfold restartFourOneFactor at hxOne
      rw [aeval_X_sub_C_apply] at hxOne
      exact sub_eq_zero.mp hxOne
    have hATwo : A xTwo = (2 : ℝ) • xTwo := by
      unfold restartFourTwoFactor at hxTwo
      rw [aeval_X_sub_C_apply] at hxTwo
      exact sub_eq_zero.mp hxTwo
    have hRMinus : R xMinus = Real.exp (T * (-1 : ℝ)) • xMinus := by
      apply fullStepReturnLinearization_eigenvector G hG hzero T (-1) xMinus
      rw [hA]
      exact hAMinus
    have hROne : R xOne = Real.exp (T * (1 : ℝ)) • xOne := by
      apply fullStepReturnLinearization_eigenvector G hG hzero T 1 xOne
      rw [hA]
      exact hAOne
    have hRTwo : R xTwo = Real.exp (T * (2 : ℝ)) • xTwo := by
      apply fullStepReturnLinearization_eigenvector G hG hzero T 2 xTwo
      rw [hA]
      exact hATwo
    have hRHopf : R xHopf = xHopf := by
      apply fullStepReturnLinearization_eq_self_of_hopfQuadratic
        G hG hzero d.omegaStar homega A hA xHopf
      simpa only [restartFourHopfFactor] using hxHopf
    have hRShift : R xShift = Real.exp T • xShift := by
      apply fullStepReturnLinearization_eq_exp_smul_of_shiftedHopfQuadratic
        G hG hzero d.omegaStar homega A hA xShift
      simpa only [restartFourShiftedHopfFactor] using hxShift
    have hfixR : R x = x := by
      rw [hR]
      exact hfix
    have hsum :
        (Real.exp (T * (-1 : ℝ)) - 1) • xMinus +
          (Real.exp (T * (1 : ℝ)) - 1) • xOne +
          (Real.exp (T * (2 : ℝ)) - 1) • xTwo +
          (Real.exp T - 1) • xShift = 0 := by
      calc
        _ = R x - x := by
          rw [hxDecomp, map_add, map_add, map_add, map_add,
            hRMinus, hROne, hRTwo, hRHopf, hRShift]
          module
        _ = 0 := sub_eq_zero.mpr hfixR
    have hTpos : 0 < T := by
      dsimp [T, hopfBasePeriod]
      positivity
    have hcoefMinus : Real.exp (T * (-1 : ℝ)) - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact ne_of_lt (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hcoefOne : Real.exp (T * (1 : ℝ)) - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact ne_of_gt (Real.one_lt_exp_iff.mpr (by nlinarith))
    have hcoefTwo : Real.exp (T * (2 : ℝ)) - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact ne_of_gt (Real.one_lt_exp_iff.mpr (by nlinarith))
    have hcoefShift : Real.exp T - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact ne_of_gt (Real.one_lt_exp_iff.mpr hTpos)

    have hxOne_afterMinus :
        aeval A (restartFourAfterMinusFactor d.omegaStar) xOne = 0 := by
      unfold restartFourAfterMinusFactor
      exact aeval_mul_apply_eq_zero_of_left A restartFourOneFactor
        (restartFourTwoFactor *
          (restartFourHopfFactor d.omegaStar *
            restartFourShiftedHopfFactor d.omegaStar)) xOne hxOne
    have hxTwo_afterOne :
        aeval A (restartFourAfterOneFactor d.omegaStar) xTwo = 0 := by
      unfold restartFourAfterOneFactor
      exact aeval_mul_apply_eq_zero_of_left A restartFourTwoFactor
        (restartFourHopfFactor d.omegaStar *
          restartFourShiftedHopfFactor d.omegaStar) xTwo hxTwo
    have hxTwo_afterMinus :
        aeval A (restartFourAfterMinusFactor d.omegaStar) xTwo = 0 := by
      unfold restartFourAfterMinusFactor
      exact aeval_mul_apply_eq_zero_of_right A restartFourOneFactor
        (restartFourTwoFactor *
          (restartFourHopfFactor d.omegaStar *
            restartFourShiftedHopfFactor d.omegaStar)) xTwo hxTwo_afterOne
    have hxShift_quadratic :
        aeval A (restartFourQuadraticFactors d.omegaStar) xShift = 0 := by
      unfold restartFourQuadraticFactors
      exact aeval_mul_apply_eq_zero_of_right A
        (restartFourHopfFactor d.omegaStar)
        (restartFourShiftedHopfFactor d.omegaStar) xShift hxShift
    have hxShift_afterOne :
        aeval A (restartFourAfterOneFactor d.omegaStar) xShift = 0 := by
      unfold restartFourAfterOneFactor
      exact aeval_mul_apply_eq_zero_of_right A restartFourTwoFactor
        (restartFourHopfFactor d.omegaStar *
          restartFourShiftedHopfFactor d.omegaStar) xShift hxShift_quadratic
    have hxShift_afterMinus :
        aeval A (restartFourAfterMinusFactor d.omegaStar) xShift = 0 := by
      unfold restartFourAfterMinusFactor
      exact aeval_mul_apply_eq_zero_of_right A restartFourOneFactor
        (restartFourTwoFactor *
          (restartFourHopfFactor d.omegaStar *
            restartFourShiftedHopfFactor d.omegaStar)) xShift hxShift_afterOne

    have hsplitMinus :
        (Real.exp (T * (-1 : ℝ)) - 1) • xMinus +
          ((Real.exp (T * (1 : ℝ)) - 1) • xOne +
            (Real.exp (T * (2 : ℝ)) - 1) • xTwo +
            (Real.exp T - 1) • xShift) = 0 := by
      simpa only [add_assoc] using hsum
    have hkillMinus : aeval A restartFourMinusOneFactor
        ((Real.exp (T * (-1 : ℝ)) - 1) • xMinus) = 0 := by
      rw [map_smul, hxMinus, smul_zero]
    have hkillAfterMinus : aeval A (restartFourAfterMinusFactor d.omegaStar)
        ((Real.exp (T * (1 : ℝ)) - 1) • xOne +
          (Real.exp (T * (2 : ℝ)) - 1) • xTwo +
          (Real.exp T - 1) • xShift) = 0 := by
      simp [hxOne_afterMinus, hxTwo_afterMinus, hxShift_afterMinus]
    have hscaledMinusZero :=
      (eq_zero_and_eq_zero_of_coprime_aeval_add_eq_zero A
        (restartFourMinusOneFactor_coprime_afterMinus d.omegaStar)
        hkillMinus hkillAfterMinus hsplitMinus).1
    have hxMinusZero : xMinus = 0 :=
      (smul_eq_zero.mp hscaledMinusZero).resolve_left hcoefMinus

    have hsumOne :
        (Real.exp (T * (1 : ℝ)) - 1) • xOne +
          ((Real.exp (T * (2 : ℝ)) - 1) • xTwo +
            (Real.exp T - 1) • xShift) = 0 := by
      rw [hxMinusZero, smul_zero, zero_add] at hsum
      simpa only [add_assoc] using hsum
    have hkillOne : aeval A restartFourOneFactor
        ((Real.exp (T * (1 : ℝ)) - 1) • xOne) = 0 := by
      rw [map_smul, hxOne, smul_zero]
    have hkillAfterOne : aeval A (restartFourAfterOneFactor d.omegaStar)
        ((Real.exp (T * (2 : ℝ)) - 1) • xTwo +
          (Real.exp T - 1) • xShift) = 0 := by
      simp [hxTwo_afterOne, hxShift_afterOne]
    have hscaledOneZero :=
      (eq_zero_and_eq_zero_of_coprime_aeval_add_eq_zero A
        (restartFourOneFactor_coprime_afterOne d.omegaStar
          (ne_of_gt homega)) hkillOne hkillAfterOne hsumOne).1
    have hxOneZero : xOne = 0 :=
      (smul_eq_zero.mp hscaledOneZero).resolve_left hcoefOne

    have hsumTwo :
        (Real.exp (T * (2 : ℝ)) - 1) • xTwo +
          (Real.exp T - 1) • xShift = 0 := by
      rw [hxOneZero, smul_zero, zero_add] at hsumOne
      exact hsumOne
    have hkillTwo : aeval A restartFourTwoFactor
        ((Real.exp (T * (2 : ℝ)) - 1) • xTwo) = 0 := by
      rw [map_smul, hxTwo, smul_zero]
    have hkillQuadratic : aeval A (restartFourQuadraticFactors d.omegaStar)
        ((Real.exp T - 1) • xShift) = 0 := by
      simp [hxShift_quadratic]
    have hscaledTwoZero :=
      (eq_zero_and_eq_zero_of_coprime_aeval_add_eq_zero A
        (restartFourTwoFactor_coprime_quadratics d.omegaStar)
        hkillTwo hkillQuadratic hsumTwo).1
    have hxTwoZero : xTwo = 0 :=
      (smul_eq_zero.mp hscaledTwoZero).resolve_left hcoefTwo
    have hxShiftScaled : (Real.exp T - 1) • xShift = 0 := by
      rw [hxTwoZero, smul_zero, zero_add] at hsumTwo
      exact hsumTwo
    have hxShiftZero : xShift = 0 :=
      (smul_eq_zero.mp hxShiftScaled).resolve_left hcoefShift
    have hxEqHopf : x = xHopf := by
      rw [hxDecomp, hxMinusZero, hxOneZero, hxTwoZero, hxShiftZero]
      module
    rw [hxEqHopf]
    exact hxHopf
  · intro hx
    rw [← hR]
    apply fullStepReturnLinearization_eq_self_of_hopfQuadratic
      G hG hzero d.omegaStar homega A hA x
    simpa only [restartFourHopfFactor] using hx

end

end ProofProject
