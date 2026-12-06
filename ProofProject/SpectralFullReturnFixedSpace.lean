module

public import ProofProject.SpectralGeneralizedReturnFixed
public import ProofProject.RestartFourHopfKernelSpan

@[expose] public section


/-!
# Fixed space of the arbitrary-restart source return

The characteristic factorization is split into five coprime real primary
components.  The only repeated component is handled by the commuting-return
generalized-eigenvector lemma, giving exactly the pure Hopf plane as the
fixed space.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 4000000

/-- The repeated real primary factor at eigenvalue one. -/
def spectralOnePrimaryFactor (r : ℕ) : ℝ[X] :=
  (X - C 1) ^ (r - 3)

/-- The product of all factors complementary to the repeated unit factor. -/
def spectralAfterOnePrimaryFactor (omega : ℝ) : ℝ[X] :=
  restartFourMinusOneFactor *
    (restartFourTwoFactor *
      (restartFourHopfFactor omega * restartFourShiftedHopfFactor omega))

/-- The product after the minus-one factor once the repeated unit factor
has been removed. -/
def spectralAfterMinusFactor (omega : ℝ) : ℝ[X] :=
  restartFourTwoFactor *
    (restartFourHopfFactor omega * restartFourShiftedHopfFactor omega)

theorem spectralOnePrimaryFactor_coprime_after
    (r : ℕ) (omega : ℝ) (homega : omega ≠ 0) :
    IsCoprime (spectralOnePrimaryFactor r)
      (spectralAfterOnePrimaryFactor omega) := by
  have heval : (spectralAfterOnePrimaryFactor omega).eval 1 ≠ 0 := by
    have heq : (spectralAfterOnePrimaryFactor omega).eval 1 =
        -2 * (1 + omega ^ 2) * omega ^ 2 := by
      simp [spectralAfterOnePrimaryFactor,
        restartFourMinusOneFactor, restartFourTwoFactor,
        restartFourHopfFactor, restartFourShiftedHopfFactor]
      ring
    rw [heq]
    exact mul_ne_zero (by positivity) (pow_ne_zero 2 homega)
  have hlinear := isCoprime_X_sub_C_of_eval_ne_zero
    (1 : ℝ) (spectralAfterOnePrimaryFactor omega) heval
  exact hlinear.pow_left

theorem spectralMinusOneFactor_coprime_afterMinus
    (omega : ℝ) :
    IsCoprime restartFourMinusOneFactor
      (spectralAfterMinusFactor omega) := by
  have heval : (spectralAfterMinusFactor omega).eval (-1) ≠ 0 := by
    have heq : (spectralAfterMinusFactor omega).eval (-1) =
        -3 * (1 + omega ^ 2) * (4 + omega ^ 2) := by
      simp [spectralAfterMinusFactor, restartFourTwoFactor,
        restartFourHopfFactor, restartFourShiftedHopfFactor]
      ring
    rw [heq]
    positivity
  have h := isCoprime_X_sub_C_of_eval_ne_zero
    (-1 : ℝ) (spectralAfterMinusFactor omega) heval
  simpa [restartFourMinusOneFactor] using h

/-- Cayley--Hamilton and the four elementary coprimality calculations give
the five primary components uniformly in `r`. -/
theorem SpectralElevatableHopfConfiguration.exists_five_kernel_decomposition
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : Fin (r + 3) → ℝ) :
    let A := source.hopfFamily.linearData.linearization.toLin'
    let omega := source.hopfFamily.linearData.frequency
    ∃ xOne xMinus xTwo xHopf xShift : Fin (r + 3) → ℝ,
      x = xOne + xMinus + xTwo + xHopf + xShift ∧
      aeval A (spectralOnePrimaryFactor r) xOne = 0 ∧
      aeval A restartFourMinusOneFactor xMinus = 0 ∧
      aeval A restartFourTwoFactor xTwo = 0 ∧
      aeval A (restartFourHopfFactor omega) xHopf = 0 ∧
      aeval A (restartFourShiftedHopfFactor omega) xShift = 0 := by
  dsimp only
  let A := source.hopfFamily.linearData.linearization.toLin'
  let omega := source.hopfFamily.linearData.frequency
  have hchar : A.charpoly =
      spectralOnePrimaryFactor r *
        spectralAfterOnePrimaryFactor omega := by
    rw [Matrix.charpoly_toLin']
    rw [source.hopfBase_charpoly_factorization]
    unfold spectralOnePrimaryFactor
      spectralAfterOnePrimaryFactor
    unfold restartFourMinusOneFactor restartFourTwoFactor
      restartFourHopfFactor restartFourShiftedHopfFactor
    ring
  have hkill : aeval A
      (spectralOnePrimaryFactor r *
        spectralAfterOnePrimaryFactor omega) x = 0 := by
    rw [← hchar, LinearMap.aeval_self_charpoly]
    rfl
  obtain ⟨xOne, xAfterOne, hx, hxOne, hxAfterOne⟩ :=
    exists_coprime_aeval_decomposition A
      (spectralOnePrimaryFactor_coprime_after r omega
        source.hopfFamily.linearData.frequency_pos.ne') hkill
  have hAfterOne : spectralAfterOnePrimaryFactor omega =
      restartFourMinusOneFactor * spectralAfterMinusFactor omega := by
    rfl
  rw [hAfterOne] at hxAfterOne
  obtain ⟨xMinus, xAfterMinus, hxRest, hxMinus, hxAfterMinus⟩ :=
    exists_coprime_aeval_decomposition A
      (spectralMinusOneFactor_coprime_afterMinus omega) hxAfterOne
  have hAfterMinus : spectralAfterMinusFactor omega =
      restartFourTwoFactor * restartFourQuadraticFactors omega := by
    rfl
  rw [hAfterMinus] at hxAfterMinus
  obtain ⟨xTwo, xQuadratic, hxRestTwo, hxTwo, hxQuadratic⟩ :=
    exists_coprime_aeval_decomposition A
      (restartFourTwoFactor_coprime_quadratics omega) hxAfterMinus
  obtain ⟨xHopf, xShift, hxRestThree, hxHopf, hxShift⟩ :=
    exists_coprime_aeval_decomposition A
      (restartFourHopfFactor_coprime_shiftedHopfFactor omega) hxQuadratic
  refine ⟨xOne, xMinus, xTwo, xHopf, xShift, ?_, hxOne,
    hxMinus, hxTwo, hxHopf, hxShift⟩
  rw [hx, hxRest, hxRestTwo, hxRestThree]
  module

/-- The full-period return shooting representative. -/
def spectralFullReturn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (Fin (r + 3) → ℝ) →L[ℝ] (Fin (r + 3) → ℝ) :=
  fullStepReturnLinearization
    (spectralCenteredShootingField source)
    (spectralCenteredShootingField_contDiff_two source)
    (spectralCenteredShootingField_zero source 0)
    (hopfBasePeriod source.hopfFamily.linearData.frequency)

/-- Exact fixed-space identification for every restart
length at least four. -/
theorem SpectralElevatableHopfConfiguration.fullReturn_fixed_iff_hopfKernel
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : Fin (r + 3) → ℝ) :
    spectralFullReturn source x = x ↔
      aeval source.hopfFamily.linearData.linearization.toLin'
        (restartFourHopfFactor source.hopfFamily.linearData.frequency) x = 0 := by
  let G := spectralCenteredShootingField source
  let hG := spectralCenteredShootingField_contDiff_two source
  let hzero : G (0, 0) = 0 := by simp [G]
  let omega := source.hopfFamily.linearData.frequency
  let T := hopfBasePeriod omega
  let A : Module.End ℝ (Fin (r + 3) → ℝ) :=
    source.hopfFamily.linearData.linearization.toLin'
  let R := fullStepReturnLinearization G hG hzero T
  have homega : 0 < omega := source.hopfFamily.linearData.frequency_pos
  have hA : fderiv ℝ (fun y : Fin (r + 3) → ℝ ↦ G (0, y)) 0 =
      (Module.End.toContinuousLinearMap (Fin (r + 3) → ℝ)) A := by
    have hsource := spectralCenteredShootingField_state_fderiv source
    have hcontinuous :
        LinearMap.toContinuousLinearMap A =
          (Module.End.toContinuousLinearMap (Fin (r + 3) → ℝ)) A := by
      ext y
      rfl
    simpa only [G, A, hcontinuous] using hsource
  have hR : R = spectralFullReturn source := by rfl
  constructor
  · intro hfix
    obtain ⟨xOne, xMinus, xTwo, xHopf, xShift, hxDecomp,
        hxOne, hxMinus, hxTwo, hxHopf, hxShift⟩ :=
      source.exists_five_kernel_decomposition x
    change aeval A (spectralOnePrimaryFactor r) xOne = 0 at hxOne
    change aeval A restartFourMinusOneFactor xMinus = 0 at hxMinus
    change aeval A restartFourTwoFactor xTwo = 0 at hxTwo
    change aeval A (restartFourHopfFactor omega) xHopf = 0 at hxHopf
    change aeval A (restartFourShiftedHopfFactor omega) xShift = 0 at hxShift
    have hMinusFactor : restartFourMinusOneFactor = X - C (-1 : ℝ) := by
      simp [restartFourMinusOneFactor]
    have hAMinus : A xMinus = (-1 : ℝ) • xMinus := by
      rw [hMinusFactor, aeval_X_sub_C_apply] at hxMinus
      exact sub_eq_zero.mp hxMinus
    have hATwo : A xTwo = (2 : ℝ) • xTwo := by
      unfold restartFourTwoFactor at hxTwo
      rw [aeval_X_sub_C_apply] at hxTwo
      exact sub_eq_zero.mp hxTwo
    have hRMinus : R xMinus = Real.exp (T * (-1 : ℝ)) • xMinus := by
      apply fullStepReturnLinearization_eigenvector G hG hzero T (-1) xMinus
      rw [hA]
      exact hAMinus
    have hRTwo : R xTwo = Real.exp (T * (2 : ℝ)) • xTwo := by
      apply fullStepReturnLinearization_eigenvector G hG hzero T 2 xTwo
      rw [hA]
      exact hATwo
    have hRHopf : R xHopf = xHopf := by
      apply fullStepReturnLinearization_eq_self_of_hopfQuadratic
        G hG hzero omega homega A hA xHopf
      simpa only [restartFourHopfFactor] using hxHopf
    have hRShift : R xShift = Real.exp T • xShift := by
      apply fullStepReturnLinearization_eq_exp_smul_of_shiftedHopfQuadratic
        G hG hzero omega homega A hA xShift
      simpa only [restartFourShiftedHopfFactor] using hxShift
    have hfixR : R x = x := by rw [hR]; exact hfix
    have hsum :
        (R xOne - xOne) +
          (Real.exp (T * (-1 : ℝ)) - 1) • xMinus +
          (Real.exp (T * (2 : ℝ)) - 1) • xTwo +
          (Real.exp T - 1) • xShift = 0 := by
      calc
        _ = R x - x := by
          rw [hxDecomp, map_add, map_add, map_add, map_add,
            hRMinus, hRTwo, hRHopf, hRShift]
          module
        _ = 0 := sub_eq_zero.mpr hfixR
    have hcomm : Commute R.toLinearMap A := by
      have hc := fullStepReturnLinearization_commute_stateDerivative
        G hG hzero T
      have hc' : Commute R ((Module.End.toContinuousLinearMap
          (Fin (r + 3) → ℝ)) A) := by
        simpa only [hA] using hc
      apply LinearMap.ext
      intro y
      exact congrArg (fun L : (Fin (r + 3) → ℝ) →L[ℝ]
        (Fin (r + 3) → ℝ) ↦ L y) hc'.eq
    have hOnePreserved : aeval A (spectralOnePrimaryFactor r)
        (R xOne - xOne) = 0 := by
      have hpreserved := aeval_apply_eq_zero_preserved_of_commute
        R.toLinearMap A hcomm (spectralOnePrimaryFactor r) xOne hxOne
      change aeval A (spectralOnePrimaryFactor r) (R xOne) = 0
        at hpreserved
      rw [map_sub, hpreserved, hxOne, sub_self]
    have hrestMinus : aeval A (spectralAfterOnePrimaryFactor omega)
        xMinus = 0 := by
      exact aeval_apply_eq_zero_of_dvd A (by
        refine ⟨spectralAfterMinusFactor omega, ?_⟩
        rfl) xMinus hxMinus
    have hrestTwo : aeval A (spectralAfterOnePrimaryFactor omega)
        xTwo = 0 := by
      exact aeval_apply_eq_zero_of_dvd A (by
        refine ⟨restartFourMinusOneFactor *
          (restartFourHopfFactor omega * restartFourShiftedHopfFactor omega), ?_⟩
        unfold spectralAfterOnePrimaryFactor
        ring) xTwo hxTwo
    have hrestShift : aeval A (spectralAfterOnePrimaryFactor omega)
        xShift = 0 := by
      exact aeval_apply_eq_zero_of_dvd A (by
        refine ⟨restartFourMinusOneFactor * restartFourTwoFactor *
          restartFourHopfFactor omega, ?_⟩
        unfold spectralAfterOnePrimaryFactor
        ring) xShift hxShift
    have hrestScaled : aeval A (spectralAfterOnePrimaryFactor omega)
        ((Real.exp (T * (-1 : ℝ)) - 1) • xMinus +
          (Real.exp (T * (2 : ℝ)) - 1) • xTwo +
          (Real.exp T - 1) • xShift) = 0 := by
      simp [hrestMinus, hrestTwo, hrestShift]
    have hsplit : (R xOne - xOne) +
        ((Real.exp (T * (-1 : ℝ)) - 1) • xMinus +
          (Real.exp (T * (2 : ℝ)) - 1) • xTwo +
          (Real.exp T - 1) • xShift) = 0 := by
      simpa only [add_assoc] using hsum
    have hOneFixed :=
      (eq_zero_and_eq_zero_of_coprime_aeval_add_eq_zero A
        (spectralOnePrimaryFactor_coprime_after r omega homega.ne')
        hOnePreserved hrestScaled hsplit).1
    have hxOneFix : R xOne = xOne := sub_eq_zero.mp hOneFixed
    have hExpOne : Real.exp (T * (1 : ℝ)) ≠ 1 := by
      apply ne_of_gt
      rw [Real.one_lt_exp_iff]
      dsimp [T, hopfBasePeriod]
      positivity
    have hxOneZero : xOne = 0 := by
      apply eq_zero_of_fullStepReturn_fixed_of_linearFactor_pow
        G hG hzero T 1 A hA (r - 3) xOne
      · simpa only [spectralOnePrimaryFactor] using hxOne
      · exact hxOneFix
      · exact hExpOne
    have hsumRest :
        (Real.exp (T * (-1 : ℝ)) - 1) • xMinus +
          (Real.exp (T * (2 : ℝ)) - 1) • xTwo +
          (Real.exp T - 1) • xShift = 0 := by
      rw [hxOneZero, map_zero, sub_self, zero_add] at hsplit
      exact hsplit
    have hTpos : 0 < T := by
      dsimp [T, hopfBasePeriod]
      positivity
    have hcoefMinus : Real.exp (T * (-1 : ℝ)) - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact ne_of_lt (Real.exp_lt_one_iff.mpr (by
        nlinarith))
    have hcoefTwo : Real.exp (T * (2 : ℝ)) - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact ne_of_gt (Real.one_lt_exp_iff.mpr (by
        nlinarith))
    have hcoefShift : Real.exp T - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact ne_of_gt (Real.one_lt_exp_iff.mpr hTpos)
    have hafterMinusTwo : aeval A (spectralAfterMinusFactor omega)
        xTwo = 0 := by
      exact aeval_apply_eq_zero_of_dvd A (by
        refine ⟨restartFourHopfFactor omega *
          restartFourShiftedHopfFactor omega, ?_⟩
        rfl) xTwo hxTwo
    have hafterMinusShift : aeval A (spectralAfterMinusFactor omega)
        xShift = 0 := by
      exact aeval_apply_eq_zero_of_dvd A (by
        refine ⟨restartFourTwoFactor * restartFourHopfFactor omega, ?_⟩
        unfold spectralAfterMinusFactor
        ring) xShift hxShift
    have hsplitMinus :
        (Real.exp (T * (-1 : ℝ)) - 1) • xMinus +
          ((Real.exp (T * (2 : ℝ)) - 1) • xTwo +
            (Real.exp T - 1) • xShift) = 0 := by
      simpa only [add_assoc] using hsumRest
    have hkillMinus : aeval A restartFourMinusOneFactor
        ((Real.exp (T * (-1 : ℝ)) - 1) • xMinus) = 0 := by
      simp [hxMinus]
    have hkillAfterMinus : aeval A (spectralAfterMinusFactor omega)
        ((Real.exp (T * (2 : ℝ)) - 1) • xTwo +
          (Real.exp T - 1) • xShift) = 0 := by
      simp [hafterMinusTwo, hafterMinusShift]
    have hxMinusScaled :=
      (eq_zero_and_eq_zero_of_coprime_aeval_add_eq_zero A
        (spectralMinusOneFactor_coprime_afterMinus omega)
        hkillMinus hkillAfterMinus hsplitMinus).1
    have hxMinusZero : xMinus = 0 :=
      (smul_eq_zero.mp hxMinusScaled).resolve_left hcoefMinus
    have hsumTwo :
        (Real.exp (T * (2 : ℝ)) - 1) • xTwo +
          (Real.exp T - 1) • xShift = 0 := by
      rw [hxMinusZero, smul_zero, zero_add] at hsumRest
      exact hsumRest
    have hkillTwo : aeval A restartFourTwoFactor
        ((Real.exp (T * (2 : ℝ)) - 1) • xTwo) = 0 := by
      simp [hxTwo]
    have hkillQuadratic : aeval A (restartFourQuadraticFactors omega)
        ((Real.exp T - 1) • xShift) = 0 := by
      unfold restartFourQuadraticFactors
      simp [hxShift]
    have hxTwoScaled :=
      (eq_zero_and_eq_zero_of_coprime_aeval_add_eq_zero A
        (restartFourTwoFactor_coprime_quadratics omega)
        hkillTwo hkillQuadratic hsumTwo).1
    have hxTwoZero : xTwo = 0 :=
      (smul_eq_zero.mp hxTwoScaled).resolve_left hcoefTwo
    have hxShiftScaled : (Real.exp T - 1) • xShift = 0 := by
      rw [hxTwoZero, smul_zero, zero_add] at hsumTwo
      exact hsumTwo
    have hxShiftZero : xShift = 0 :=
      (smul_eq_zero.mp hxShiftScaled).resolve_left hcoefShift
    have hxEqHopf : x = xHopf := by
      rw [hxDecomp, hxOneZero, hxMinusZero, hxTwoZero, hxShiftZero]
      module
    rw [hxEqHopf]
    exact hxHopf
  · intro hx
    rw [← hR]
    apply fullStepReturnLinearization_eq_self_of_hopfQuadratic
      G hG hzero omega homega A hA x
    simpa only [restartFourHopfFactor] using hx

end

end ProofProject
