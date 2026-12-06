module
public import ProofProject.SpectralVisibleHopfShootingBranchLocalized

/-! The finite-dimensional shooting argument for an analytic equilibrium
family with the characteristic polynomial of the reduced Forsythe field.
The unsigned proof in ProofProject uses this argument inside an interpolating
polynomial construction. Here the shooting hypotheses concern only the
field, its derivative, and the observable. This allows either sign of
external mass. Proofs adapted from the corresponding modules listed below,
by the authors of the accompanying Forsythe verification. -/

@[expose] public section
namespace ProofProject
noncomputable section
open Filter Polynomial Set
open scoped Topology
set_option maxHeartbeats 4000000

structure SignedHopfFamily (r : ℕ) where
  hopfFamily : AnalyticVisibleHopfFamilySeed (r + 3)
  hopfCharacteristic : SpectralHopfCharacteristicGerm r hopfFamily
  hopf_visible_recovery : hopfFamily.linearData.visibleIndex = 0

def SignedHopfFamily.parameter {r} (source : SignedHopfFamily r) := source.hopfFamily.parameter
def SignedHopfFamily.parameterDomain {r} (_source : SignedHopfFamily r) : Set ℝ := univ
theorem SignedHopfFamily.parameterDomain_mem_nhds {r} (source : SignedHopfFamily r) :
    source.parameterDomain ∈ 𝓝 source.parameter := Filter.univ_mem


-- Adapted from ProofProject.SpectralLocalHopfShootingBase.
def signedCenteredField
    {r : ℕ} (source : SignedHopfFamily r) :
    ℝ × (Fin (r + 3) → ℝ) → (Fin (r + 3) → ℝ) :=
  globalCenteredAnalyticHopfField source.hopfFamily

theorem signedCenteredField_contDiff_two
    {r : ℕ} (source : SignedHopfFamily r) :
    ContDiff ℝ 2 (signedCenteredField source) := by
  exact (globalCenteredAnalyticHopfField_contDiff source.hopfFamily).of_le
    (by norm_num)

@[simp] theorem signedCenteredField_zero
    {r : ℕ} (source : SignedHopfFamily r)
    (mu : ℝ) :
    signedCenteredField source (mu, 0) = 0 := by
  simp [signedCenteredField]


theorem signedCenteredField_state_fderiv
    {r : ℕ} (source : SignedHopfFamily r) :
    fderiv ℝ
        (fun x : Fin (r + 3) → ℝ ↦
          signedCenteredField source (0, x)) 0 =
      ((source.hopfFamily.linearData.linearization).toLin'
        ).toContinuousLinearMap := by
  exact (globalCenteredAnalyticHopfField_hasFDerivAt_state
    source.hopfFamily).fderiv

-- Adapted from ProofProject.SpectralHopfBaseFactorization.
theorem SignedHopfFamily.hopfBase_reducedCoefficients
    {r : ℕ} (source : SignedHopfFamily r) :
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

-- Adapted from ProofProject.SpectralHopfBaseFactorization.
theorem SignedHopfFamily.hopfBase_charpoly_factorization
    {r : ℕ} (source : SignedHopfFamily r) :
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

-- Adapted from ProofProject.SpectralFullReturnFixedSpace.
theorem SignedHopfFamily.exists_five_kernel_decomposition
    {r : ℕ} (source : SignedHopfFamily r)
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


def signedFullReturn
    {r : ℕ} (source : SignedHopfFamily r) :
    (Fin (r + 3) → ℝ) →L[ℝ] (Fin (r + 3) → ℝ) :=
  fullStepReturnLinearization
    (signedCenteredField source)
    (signedCenteredField_contDiff_two source)
    (signedCenteredField_zero source 0)
    (hopfBasePeriod source.hopfFamily.linearData.frequency)


theorem SignedHopfFamily.fullReturn_fixed_iff_hopfKernel
    {r : ℕ} (source : SignedHopfFamily r)
    (x : Fin (r + 3) → ℝ) :
    signedFullReturn source x = x ↔
      aeval source.hopfFamily.linearData.linearization.toLin'
        (restartFourHopfFactor source.hopfFamily.linearData.frequency) x = 0 := by
  let G := signedCenteredField source
  let hG := signedCenteredField_contDiff_two source
  let hzero : G (0, 0) = 0 := by simp [G]
  let omega := source.hopfFamily.linearData.frequency
  let T := hopfBasePeriod omega
  let A : Module.End ℝ (Fin (r + 3) → ℝ) :=
    source.hopfFamily.linearData.linearization.toLin'
  let R := fullStepReturnLinearization G hG hzero T
  have homega : 0 < omega := source.hopfFamily.linearData.frequency_pos
  have hA : fderiv ℝ (fun y : Fin (r + 3) → ℝ ↦ G (0, y)) 0 =
      (Module.End.toContinuousLinearMap (Fin (r + 3) → ℝ)) A := by
    have hsource := signedCenteredField_state_fderiv source
    have hcontinuous :
        LinearMap.toContinuousLinearMap A =
          (Module.End.toContinuousLinearMap (Fin (r + 3) → ℝ)) A := by
      ext y
      rfl
    simpa only [G, A, hcontinuous] using hsource
  have hR : R = signedFullReturn source := by rfl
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

-- Adapted from ProofProject.SpectralHopfReturnGeometry.
theorem SignedHopfFamily.charpoly_eq_hopf_mul_nonHopf
    {r : ℕ} (source : SignedHopfFamily r) :
    source.hopfFamily.linearData.linearization.toLin'.charpoly =
      restartFourHopfFactor source.hopfFamily.linearData.frequency *
        spectralNonHopfFactor r
          source.hopfFamily.linearData.frequency := by
  rw [Matrix.charpoly_toLin', source.hopfBase_charpoly_factorization]
  unfold restartFourHopfFactor spectralNonHopfFactor
    spectralOnePrimaryFactor restartFourMinusOneFactor
    restartFourTwoFactor restartFourShiftedHopfFactor
  ring


theorem SignedHopfFamily.fullReturn_fixed_le_span_of_realHopfPair
    {r : ℕ} (source : SignedHopfFamily r)
    (u v : Fin (r + 3) → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : source.hopfFamily.linearData.linearization.mulVec u =
      (-source.hopfFamily.linearData.frequency) • v)
    (hv : source.hopfFamily.linearData.linearization.mulVec v =
      source.hopfFamily.linearData.frequency • u) :
    ∀ z : Fin (r + 3) → ℝ,
      (signedFullReturn source - 1) z = 0 →
        z ∈ Submodule.span ℝ ({u, v} : Set (Fin (r + 3) → ℝ)) := by
  let A := source.hopfFamily.linearData.linearization
  let omega := source.hopfFamily.linearData.frequency
  have hkernel := spectralRealHopfKernel_eq_span_of_pair
    A omega source.hopfFamily.linearData.frequency_pos.ne'
      source.hopfFamily.linearData.positiveRootSimple u v hnonzero hu hv
  intro z hz
  have hzfix : signedFullReturn source z = z := by
    change signedFullReturn source z - z = 0 at hz
    exact sub_eq_zero.mp hz
  have hzker := (source.fullReturn_fixed_iff_hopfKernel z).mp hzfix
  have hzker' : z ∈ spectralRealHopfKernel A omega := by
    simpa only [spectralRealHopfKernel, restartFourHopfFactor,
      A, omega, LinearMap.mem_ker] using hzker
  rw [hkernel] at hzker'
  exact hzker'


theorem SignedHopfFamily.hopfGaugesSeparate_of_realHopfPair
    {r : ℕ} (source : SignedHopfFamily r)
    (u v : Fin (r + 3) → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : source.hopfFamily.linearData.linearization.mulVec u =
      (-source.hopfFamily.linearData.frequency) • v)
    (hv : source.hopfFamily.linearData.linearization.mulVec v =
      source.hopfFamily.linearData.frequency • u) :
    HopfGaugesSeparateFixedSpace (signedFullReturn source)
      (finitePiDotSL u) (finitePiDotSL v) := by
  apply hopfGaugesSeparateFixedSpace_finitePiDot_of_le_span_pair
  exact source.fullReturn_fixed_le_span_of_realHopfPair
    u v hnonzero hu hv


theorem SignedHopfFamily.fullReturn_range_sub_one_inter_hopfKernel_eq_zero
    {r : ℕ} (source : SignedHopfFamily r)
    {y : Fin (r + 3) → ℝ}
    (hyRange : y ∈ LinearMap.range
      (signedFullReturn source - 1).toLinearMap)
    (hyHopf : aeval source.hopfFamily.linearData.linearization.toLin'
      (restartFourHopfFactor source.hopfFamily.linearData.frequency) y = 0) :
    y = 0 := by
  let A : Module.End ℝ (Fin (r + 3) → ℝ) :=
    source.hopfFamily.linearData.linearization.toLin'
  let R := signedFullReturn source
  let omega := source.hopfFamily.linearData.frequency
  let P := restartFourHopfFactor omega
  let Q := spectralNonHopfFactor r omega
  have hcoprime : IsCoprime P Q :=
    restartFourHopfFactor_coprime_spectralNonHopfFactor
      r omega source.hopfFamily.linearData.frequency_pos.ne'
  have hchar : A.charpoly = P * Q := by
    simpa only [A, P, Q] using source.charpoly_eq_hopf_mul_nonHopf
  obtain ⟨x, hxRange⟩ := hyRange
  change R x - x = y at hxRange
  have hkill : aeval A (P * Q) x = 0 := by
    rw [← hchar, LinearMap.aeval_self_charpoly]
    rfl
  obtain ⟨xHopf, xNonHopf, hxDecomp, hxHopf, hxNonHopf⟩ :=
    exists_coprime_aeval_decomposition A hcoprime hkill
  have hRHopf : R xHopf = xHopf := by
    unfold R signedFullReturn
    apply fullStepReturnLinearization_eq_self_of_hopfQuadratic
      (omega := omega) (A := A)
    · exact source.hopfFamily.linearData.frequency_pos
    · have hsource := signedCenteredField_state_fderiv source
      have hcontinuous : LinearMap.toContinuousLinearMap A =
          (Module.End.toContinuousLinearMap (Fin (r + 3) → ℝ)) A := by
        ext z
        rfl
      simpa only [A, hcontinuous] using hsource
    · simpa only [P, restartFourHopfFactor] using hxHopf
  have hcomm : Commute R.toLinearMap A := by
    unfold R signedFullReturn
    have hc := fullStepReturnLinearization_commute_stateDerivative
      (signedCenteredField source)
      (signedCenteredField_contDiff_two source)
      (signedCenteredField_zero source 0)
      (hopfBasePeriod omega)
    have hsource := signedCenteredField_state_fderiv source
    have hcontinuous : LinearMap.toContinuousLinearMap A =
        (Module.End.toContinuousLinearMap (Fin (r + 3) → ℝ)) A := by
      ext z
      rfl
    rw [signedCenteredField_state_fderiv source] at hc
    have hcLinear : Commute
        (fullStepReturnLinearization
          (signedCenteredField source)
          (signedCenteredField_contDiff_two source)
          (signedCenteredField_zero source 0)
          (hopfBasePeriod omega))
        (LinearMap.toContinuousLinearMap A) := by
      simpa only [A] using hc
    have hc' : Commute
        (fullStepReturnLinearization
          (signedCenteredField source)
          (signedCenteredField_contDiff_two source)
          (signedCenteredField_zero source 0)
          (hopfBasePeriod omega))
        ((Module.End.toContinuousLinearMap (Fin (r + 3) → ℝ)) A) := by
      rw [← hcontinuous]
      exact hcLinear
    apply LinearMap.ext
    intro z
    exact congrArg (fun L : (Fin (r + 3) → ℝ) →L[ℝ]
      (Fin (r + 3) → ℝ) ↦ L z) hc'.eq
  have hpreserved := aeval_apply_eq_zero_preserved_of_commute
    R.toLinearMap A hcomm Q xNonHopf hxNonHopf
  change aeval A Q (R xNonHopf) = 0 at hpreserved
  have hyNonHopf : aeval A Q y = 0 := by
    rw [← hxRange, hxDecomp, map_add, hRHopf]
    have hsub : xHopf + R xNonHopf - (xHopf + xNonHopf) =
        R xNonHopf - xNonHopf := by
      module
    rw [hsub, map_sub, hpreserved, hxNonHopf, sub_self]
  have hyHopf' : aeval A P y = 0 := by
    simpa only [A, P, omega] using hyHopf
  exact eq_zero_of_coprime_aeval_eq_zero A hcoprime hyHopf' hyNonHopf


theorem SignedHopfFamily.fullReturn_range_sub_one_disjoint_hopfKernel
    {r : ℕ} (source : SignedHopfFamily r) :
    Disjoint
      (LinearMap.range (signedFullReturn source - 1).toLinearMap)
      (LinearMap.ker
        (aeval source.hopfFamily.linearData.linearization.toLin'
          (restartFourHopfFactor source.hopfFamily.linearData.frequency))) := by
  rw [Submodule.disjoint_def]
  intro y hyRange hyHopf
  exact source.fullReturn_range_sub_one_inter_hopfKernel_eq_zero
    hyRange hyHopf


theorem SignedHopfFamily.hopfPlaneCoefficientsSeparateRange
    {r : ℕ} (source : SignedHopfFamily r)
    (u v : Fin (r + 3) → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : source.hopfFamily.linearData.linearization.mulVec u =
      (-source.hopfFamily.linearData.frequency) • v)
    (hv : source.hopfFamily.linearData.linearization.mulVec v =
      source.hopfFamily.linearData.frequency • u) :
    HopfPlaneCoefficientsSeparateRange (signedFullReturn source) u v := by
  apply hopfPlaneCoefficientsSeparateRange_of_disjoint
  · intro z hzSpan hzRange
    have hkernel := spectralRealHopfKernel_eq_span_of_pair
      source.hopfFamily.linearData.linearization
      source.hopfFamily.linearData.frequency
      source.hopfFamily.linearData.frequency_pos.ne'
      source.hopfFamily.linearData.positiveRootSimple u v hnonzero hu hv
    have hzHopf : aeval source.hopfFamily.linearData.linearization.toLin'
        (restartFourHopfFactor source.hopfFamily.linearData.frequency) z = 0 := by
      have hzKernel : z ∈ spectralRealHopfKernel
          source.hopfFamily.linearData.linearization
          source.hopfFamily.linearData.frequency := by
        rw [hkernel]
        exact hzSpan
      simpa only [spectralRealHopfKernel, restartFourHopfFactor,
        LinearMap.mem_ker] using hzKernel
    exact source.fullReturn_range_sub_one_inter_hopfKernel_eq_zero
      hzRange hzHopf
  · intro a b hab
    have hlin := spectral_realHopfPair_linearIndependent
      (A := source.hopfFamily.linearData.linearization.toLin')
      source.hopfFamily.linearData.frequency_pos.ne' u v hnonzero
      (by simpa only [Matrix.toLin'_apply] using hu)
      (by simpa only [Matrix.toLin'_apply] using hv)
    rw [LinearIndependent.pair_iff] at hlin
    exact hlin a b hab

-- Adapted from ProofProject.SpectralRealHopfEigenpairGeometry.
theorem SignedHopfFamily.realHopfPairOperator_ker_eq_span
    {r : ℕ} (source : SignedHopfFamily r)
    (u v : Fin (r + 3) → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : source.hopfFamily.linearData.linearization.mulVec u =
      (-source.hopfFamily.linearData.frequency) • v)
    (hv : source.hopfFamily.linearData.linearization.mulVec v =
      source.hopfFamily.linearData.frequency • u) :
    LinearMap.ker
        (realHopfPairOperator
          source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap
          0 source.hopfFamily.linearData.frequency).toLinearMap =
      Submodule.span ℝ
        ({realHopfScaleDirection u v, realHopfPhaseDirection u v} :
          Set ((Fin (r + 3) → ℝ) × (Fin (r + 3) → ℝ))) := by
  let M := source.hopfFamily.linearData.linearization
  let omega := source.hopfFamily.linearData.frequency
  let A : (Fin (r + 3) → ℝ) →L[ℝ] (Fin (r + 3) → ℝ) :=
    M.toLin'.toContinuousLinearMap
  let B := realHopfPairOperator A 0 omega
  have homega : omega ≠ 0 := source.hopfFamily.linearData.frequency_pos.ne'
  have huA : A u = (-omega) • v := by
    simpa only [A, M, omega, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply] using hu
  have hvA : A v = omega • u := by
    simpa only [A, M, omega, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply] using hv
  have hlin := spectral_realHopfPair_linearIndependent
    (A := M.toLin') homega u v hnonzero
      (by simpa only [M, omega, Matrix.toLin'_apply] using hu)
      (by simpa only [M, omega, Matrix.toLin'_apply] using hv)
  have hseparate := LinearIndependent.pair_iff.mp hlin
  have hkernelSpan := spectralRealHopfKernel_eq_span_of_pair
    M omega homega source.hopfFamily.linearData.positiveRootSimple
      u v hnonzero
      (by simpa only [M, omega] using hu)
      (by simpa only [M, omega] using hv)
  change LinearMap.ker B.toLinearMap = _
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · intro hz
    have hz₁ := congrArg Prod.fst hz
    have hz₂ := congrArg Prod.snd hz
    change A z.1 - 0 • z.1 + omega • z.2 = 0 at hz₁
    change A z.2 - omega • z.1 - 0 • z.2 = 0 at hz₂
    simp only [zero_smul, sub_zero] at hz₁ hz₂
    have hAz₁ : A z.1 = (-omega) • z.2 := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hz₁
    have hAz₂ : A z.2 = omega • z.1 := sub_eq_zero.mp hz₂
    have hzHopf := spectral_realHopfPair_mem_kernel M omega z.1 z.2
      (by simpa only [A, M, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply] using hAz₁)
      (by simpa only [A, M, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply] using hAz₂)
    rw [hkernelSpan] at hzHopf
    obtain ⟨a, b, hab₁⟩ := Submodule.mem_span_pair.mp hzHopf.1
    obtain ⟨c, e, hab₂⟩ := Submodule.mem_span_pair.mp hzHopf.2
    have hcombo :
        (omega * (b + c)) • u + (omega * (-a + e)) • v = 0 := by
      calc
        _ = A z.1 + omega • z.2 := by
          rw [← hab₁, ← hab₂, map_add, map_smul, map_smul, huA, hvA]
          module
        _ = 0 := hz₁
    obtain ⟨hbcScaled, haeScaled⟩ := hseparate _ _ hcombo
    have hbc : b + c = 0 :=
      (mul_eq_zero.mp hbcScaled).resolve_left homega
    have hae : -a + e = 0 :=
      (mul_eq_zero.mp haeScaled).resolve_left homega
    apply Submodule.mem_span_pair.mpr
    refine ⟨a, -b, ?_⟩
    apply Prod.ext
    · change a • u + (-b) • (-v) = z.1
      rw [← hab₁]
      module
    · change a • v + (-b) • u = z.2
      rw [← hab₂]
      have hc : c = -b := by linarith
      have he : e = a := by linarith
      rw [hc, he]
      module
  · intro hz
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
    have hscale : B (realHopfScaleDirection u v) = 0 := by
      apply Prod.ext
      · change A u - 0 • u + omega • v = 0
        rw [huA]
        module
      · change A v - omega • u - 0 • v = 0
        rw [hvA]
        module
    have hphase : B (realHopfPhaseDirection u v) = 0 := by
      apply Prod.ext
      · change A (-v) - 0 • (-v) + omega • u = 0
        rw [map_neg, hvA]
        module
      · change A u - omega • (-v) - 0 • u = 0
        rw [huA]
        module
    have hscaleLin : B.toLinearMap (realHopfScaleDirection u v) = 0 := hscale
    have hphaseLin : B.toLinearMap (realHopfPhaseDirection u v) = 0 := hphase
    rw [map_add, map_smul, map_smul, hscaleLin, hphaseLin]
    simp


theorem SignedHopfFamily.realHopfPairOperator_range_disjoint_ker
    {r : ℕ} (source : SignedHopfFamily r) :
    Disjoint
      (LinearMap.range
        (realHopfPairOperator
          source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap
          0 source.hopfFamily.linearData.frequency).toLinearMap)
      (LinearMap.ker
        (realHopfPairOperator
          source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap
          0 source.hopfFamily.linearData.frequency).toLinearMap) := by
  let M := source.hopfFamily.linearData.linearization
  let A : Module.End ℝ (Fin (r + 3) → ℝ) := M.toLin'
  let AC : (Fin (r + 3) → ℝ) →L[ℝ] (Fin (r + 3) → ℝ) :=
    LinearMap.toContinuousLinearMap A
  let omega := source.hopfFamily.linearData.frequency
  let B := realHopfPairOperator AC 0 omega
  let P := restartFourHopfFactor omega
  let Q := spectralNonHopfFactor r omega
  have homega : omega ≠ 0 := source.hopfFamily.linearData.frequency_pos.ne'
  have hcoprime : IsCoprime P Q :=
    restartFourHopfFactor_coprime_spectralNonHopfFactor r omega homega
  have hchar : A.charpoly = P * Q := by
    simpa only [A, M, P, Q, omega] using source.charpoly_eq_hopf_mul_nonHopf
  change Disjoint (LinearMap.range B.toLinearMap) (LinearMap.ker B.toLinearMap)
  rw [Submodule.disjoint_def]
  intro z hzRange hzKer
  obtain ⟨w, hw⟩ := hzRange
  change B w = z at hw
  change B z = 0 at hzKer
  have hw₁ := congrArg Prod.fst hw
  have hw₂ := congrArg Prod.snd hw
  have hz₁ := congrArg Prod.fst hzKer
  have hz₂ := congrArg Prod.snd hzKer
  change AC w.1 - 0 • w.1 + omega • w.2 = z.1 at hw₁
  change AC w.2 - omega • w.1 - 0 • w.2 = z.2 at hw₂
  change AC z.1 - 0 • z.1 + omega • z.2 = 0 at hz₁
  change AC z.2 - omega • z.1 - 0 • z.2 = 0 at hz₂
  simp only [zero_smul, sub_zero] at hw₁ hw₂ hz₁ hz₂
  have hw₁A : A w.1 + omega • w.2 = z.1 := by
    simpa only [AC, LinearMap.coe_toContinuousLinearMap'] using hw₁
  have hw₂A : A w.2 - omega • w.1 = z.2 := by
    simpa only [AC, LinearMap.coe_toContinuousLinearMap'] using hw₂
  have hz₁A : A z.1 + omega • z.2 = 0 := by
    simpa only [AC, LinearMap.coe_toContinuousLinearMap'] using hz₁
  have hz₂A : A z.2 - omega • z.1 = 0 := by
    simpa only [AC, LinearMap.coe_toContinuousLinearMap'] using hz₂
  have hAz₁ : A z.1 = (-omega) • z.2 := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hz₁A
  have hAz₂ : A z.2 = omega • z.1 := sub_eq_zero.mp hz₂A
  obtain ⟨hPz₁, hPz₂⟩ := spectral_realHopfPair_mem_kernel
    M omega z.1 z.2
      (by simpa only [A, M, Matrix.toLin'_apply] using hAz₁)
      (by simpa only [A, M, Matrix.toLin'_apply] using hAz₂)
  change aeval A P z.1 = 0 at hPz₁
  change aeval A P z.2 = 0 at hPz₂
  let pP : Fin (r + 3) → ℝ := aeval A P w.1
  let qP : Fin (r + 3) → ℝ := aeval A P w.2
  have hcomm (x : Fin (r + 3) → ℝ) :
      A (aeval A P x) = aeval A P (A x) := by
    dsimp only [P, restartFourHopfFactor]
    rw [spectral_aeval_hopfQuadratic_apply,
      spectral_aeval_hopfQuadratic_apply, map_add, map_smul]
  have hpPair₁ : A pP + omega • qP = 0 := by
    change A (aeval A P w.1) + omega • aeval A P w.2 = 0
    rw [hcomm, ← map_smul, ← map_add, hw₁A, hPz₁]
  have hpPair₂ : A qP - omega • pP = 0 := by
    change A (aeval A P w.2) - omega • aeval A P w.1 = 0
    rw [hcomm, ← map_smul, ← map_sub, hw₂A, hPz₂]
  have hpA : A pP = (-omega) • qP := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hpPair₁
  have hqA : A qP = omega • pP := sub_eq_zero.mp hpPair₂
  obtain ⟨hPpP, _hPqP⟩ := spectral_realHopfPair_mem_kernel
    M omega pP qP
      (by simpa only [A, M, Matrix.toLin'_apply] using hpA)
      (by simpa only [A, M, Matrix.toLin'_apply] using hqA)
  change aeval A P pP = 0 at hPpP
  have hcharKill : aeval A (P * Q) w.1 = 0 := by
    rw [← hchar, LinearMap.aeval_self_charpoly]
    rfl
  have hQpP : aeval A Q pP = 0 := by
    change aeval A Q (aeval A P w.1) = 0
    calc
      _ = aeval A (Q * P) w.1 := by simp
      _ = aeval A (P * Q) w.1 := by rw [mul_comm]
      _ = 0 := hcharKill
  have hpPZero : pP = 0 :=
    eq_zero_of_coprime_aeval_eq_zero A hcoprime hPpP hQpP
  have hPw₁ : A (A w.1) + omega ^ 2 • w.1 = 0 := by
    have hpPZero' : aeval A P w.1 = 0 := by
      simpa only [pP] using hpPZero
    simpa only [P, restartFourHopfFactor,
      spectral_aeval_hopfQuadratic_apply] using hpPZero'
  have htwiceOmegaZ₂ : (2 * omega) • z.2 = 0 := by
    calc
      (2 * omega) • z.2 =
          (A z.1 + omega • z.2) -
            (A (A w.1) + omega ^ 2 • w.1) := by
        rw [← hw₁A, ← hw₂A]
        change (2 * omega) • (A w.2 - omega • w.1) =
          (A (A w.1 + omega • w.2) +
              omega • (A w.2 - omega • w.1)) -
            (A (A w.1) + omega ^ 2 • w.1)
        rw [map_add, map_smul]
        module
      _ = 0 := by rw [hz₁A, hPw₁, sub_zero]
  have htwoOmega : 2 * omega ≠ 0 := mul_ne_zero (by norm_num) homega
  have hz₂Zero : z.2 = 0 :=
    (smul_eq_zero.mp htwiceOmegaZ₂).resolve_left htwoOmega
  have hz₁Scaled : omega • z.1 = 0 := by
    rw [hz₂Zero, map_zero, zero_sub] at hz₂A
    exact neg_eq_zero.mp hz₂A
  have hz₁Zero : z.1 = 0 :=
    (smul_eq_zero.mp hz₁Scaled).resolve_left homega
  exact Prod.ext hz₁Zero hz₂Zero

-- Adapted from ProofProject.SpectralCenteredRealHopfBranch.
def signedStateOperators
    {r : ℕ} (source : SignedHopfFamily r) :
    ℝ → ((Fin (r + 3) → ℝ) →L[ℝ] (Fin (r + 3) → ℝ)) :=
  parameterizedStateFDeriv (signedCenteredField source)

-- Adapted from ProofProject.SpectralCenteredRealHopfBranch.
structure SignedHopfBranchData
    {r : ℕ} (source : SignedHopfFamily r) where
  u₀ : Fin (r + 3) → ℝ
  v₀ : Fin (r + 3) → ℝ
  base_nonzero : u₀ ≠ 0 ∨ v₀ ≠ 0
  base_visible : u₀ 0 ≠ 0 ∨ v₀ 0 ≠ 0
  base_v_visible : v₀ 0 ≠ 0
  base_u_equation : source.hopfFamily.linearData.linearization.mulVec u₀ =
    (-source.hopfFamily.linearData.frequency) • v₀
  base_v_equation : source.hopfFamily.linearData.linearization.mulVec v₀ =
    source.hopfFamily.linearData.frequency • u₀
  sigma : ℝ → ℝ
  omega : ℝ → ℝ
  u : ℝ → Fin (r + 3) → ℝ
  v : ℝ → Fin (r + 3) → ℝ
  dsigma : ℝ
  domega : ℝ
  du : Fin (r + 3) → ℝ
  dv : Fin (r + 3) → ℝ
  sigma_zero : sigma 0 = 0
  omega_zero : omega 0 = source.hopfFamily.linearData.frequency
  u_zero : u 0 = u₀
  v_zero : v 0 = v₀
  sigma_hasDerivAt : HasDerivAt sigma dsigma 0
  omega_hasDerivAt : HasDerivAt omega domega 0
  u_hasDerivAt : HasDerivAt u du 0
  v_hasDerivAt : HasDerivAt v dv 0
  pair_eventually_nonzero : ∀ᶠ mu in nhds 0, u mu ≠ 0 ∨ v mu ≠ 0
  u_eventually_eigenpair : ∀ᶠ mu in nhds 0,
    signedStateOperators source mu (u mu) =
      sigma mu • u mu - omega mu • v mu
  v_eventually_eigenpair : ∀ᶠ mu in nhds 0,
    signedStateOperators source mu (v mu) =
      omega mu • u mu + sigma mu • v mu
  dsigma_ne_zero : dsigma ≠ 0


theorem SignedHopfFamily.exists_orientedVisibleRealHopfPair
    {r : ℕ} (source : SignedHopfFamily r) :
    ∃ u v : Fin (r + 3) → ℝ,
      (u ≠ 0 ∨ v ≠ 0) ∧
      v 0 ≠ 0 ∧
      source.hopfFamily.linearData.linearization.mulVec u =
        (-source.hopfFamily.linearData.frequency) • v ∧
      source.hopfFamily.linearData.linearization.mulVec v =
        source.hopfFamily.linearData.frequency • u := by
  obtain ⟨u, v, hnonzero, hu, hv, hvisible⟩ :=
    source.hopfFamily.linearData.realPairVisible
  have hvisible' : u 0 ≠ 0 ∨ v 0 ≠ 0 := by
    simpa [source.hopf_visible_recovery] using hvisible
  by_cases hvVisible : v 0 ≠ 0
  · exact ⟨u, v, hnonzero, hvVisible, hu, hv⟩
  · have huVisible : u 0 ≠ 0 := hvisible'.resolve_right hvVisible
    refine ⟨-v, u, Or.inr (fun h ↦ huVisible (congrFun h 0)),
      huVisible, ?_, ?_⟩
    · simpa only [Matrix.mulVec_neg, hv, neg_smul] using
        congrArg Neg.neg hv
    · simpa only [hu, neg_smul, smul_neg]


theorem SignedHopfFamily.exists_centeredRealHopfBranchData
    {r : ℕ} (source : SignedHopfFamily r) :
    Nonempty (SignedHopfBranchData source) := by
  let G := signedCenteredField source
  let A := signedStateOperators source
  have hG : ContDiff ℝ 2 G :=
    signedCenteredField_contDiff_two source
  have hA : ContDiffAt ℝ 1 A 0 := by
    exact (parameterizedStateFDeriv_contDiff_one G hG).contDiffAt
  have hA₀ : A 0 =
      source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap := by
    simpa only [A, G, signedStateOperators,
      parameterizedStateFDeriv] using
      signedCenteredField_state_fderiv source
  obtain ⟨u₀, v₀, hnonzero, hvVisible, hu₀, hv₀⟩ :=
    source.exists_orientedVisibleRealHopfPair
  have hvisible' : u₀ 0 ≠ 0 ∨ v₀ 0 ≠ 0 := Or.inr hvVisible
  let B := realHopfPairOperator
    source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap
    0 source.hopfFamily.linearData.frequency
  let ψ₁ := spectralHopfPairScaleGauge u₀ v₀
  let ψ₂ := spectralHopfPairPhaseGauge u₀ v₀
  have huBase : A 0 u₀ = (0 : ℝ) • u₀ -
      source.hopfFamily.linearData.frequency • v₀ := by
    rw [hA₀]
    change source.hopfFamily.linearData.linearization.mulVec u₀ = _
    simpa only [zero_smul, zero_sub, neg_smul] using hu₀
  have hvBase : A 0 v₀ = source.hopfFamily.linearData.frequency • u₀ +
      (0 : ℝ) • v₀ := by
    rw [hA₀]
    change source.hopfFamily.linearData.linearization.mulVec v₀ = _
    simpa only [zero_smul, add_zero] using hv₀
  have hker : LinearMap.ker B.toLinearMap =
      Submodule.span ℝ
        ({realHopfScaleDirection u₀ v₀,
          realHopfPhaseDirection u₀ v₀} :
          Set ((Fin (r + 3) → ℝ) × (Fin (r + 3) → ℝ))) := by
    simpa only [B] using source.realHopfPairOperator_ker_eq_span
      u₀ v₀ hnonzero hu₀ hv₀
  have hrangeKer : Disjoint (LinearMap.range B.toLinearMap)
      (LinearMap.ker B.toLinearMap) := by
    simpa only [B] using source.realHopfPairOperator_range_disjoint_ker
  have hrangeSpan : Disjoint (LinearMap.range B.toLinearMap)
      (Submodule.span ℝ
        ({realHopfScaleDirection u₀ v₀,
          realHopfPhaseDirection u₀ v₀} :
          Set ((Fin (r + 3) → ℝ) × (Fin (r + 3) → ℝ)))) := by
    rw [← hker]
    exact hrangeKer
  have hlin := spectral_realHopfPair_linearIndependent
    (A := source.hopfFamily.linearData.linearization.toLin')
    source.hopfFamily.linearData.frequency_pos.ne' u₀ v₀ hnonzero
      (by simpa only [Matrix.toLin'_apply] using hu₀)
      (by simpa only [Matrix.toLin'_apply] using hv₀)
  have hseparate := LinearIndependent.pair_iff.mp hlin
  have hcoeff : ∀ a b : ℝ,
      a • realHopfScaleDirection u₀ v₀ +
          b • realHopfPhaseDirection u₀ v₀ = 0 →
        a = 0 ∧ b = 0 := by
    intro a b hab
    have hab₁ := congrArg Prod.fst hab
    change a • u₀ + b • (-v₀) = 0 at hab₁
    have hfirst : a • u₀ + (-b) • v₀ = 0 := by
      calc
        _ = a • u₀ + b • (-v₀) := by module
        _ = 0 := hab₁
    obtain ⟨ha, hb⟩ := hseparate a (-b) hfirst
    exact ⟨ha, neg_eq_zero.mp hb⟩
  have hgauge := spectralHopfPairDotGauges_separate_span u₀ v₀
  obtain ⟨sigma, omega, u, v, hsigma₀, homega₀, hu₀fun, hv₀fun,
      hsigmaDiff, homegaDiff, huDiff, hvDiff, hbranch⟩ :=
    exists_contDiff_local_bordered_realHopfEigenpair
      A 0 source.hopfFamily.linearData.frequency u₀ v₀ ψ₁ ψ₂ hA
      huBase hvBase
      (by simpa only [B, hA₀] using hker)
      (by simpa only [B, hA₀] using hrangeSpan)
      hcoeff
      (by simpa only [ψ₁, ψ₂] using hgauge)
  let dsigma := deriv sigma 0
  let domega := deriv omega 0
  let du := deriv u 0
  let dv := deriv v 0
  have hsigma : HasDerivAt sigma dsigma 0 :=
    hsigmaDiff.differentiableAt (by norm_num) |>.hasDerivAt
  have homega : HasDerivAt omega domega 0 :=
    homegaDiff.differentiableAt (by norm_num) |>.hasDerivAt
  have huDeriv : HasDerivAt u du 0 :=
    huDiff.differentiableAt (by norm_num) |>.hasDerivAt
  have hvDeriv : HasDerivAt v dv 0 :=
    hvDiff.differentiableAt (by norm_num) |>.hasDerivAt
  have hnonzeroNear : ∀ᶠ mu in nhds 0, u mu ≠ 0 ∨ v mu ≠ 0 :=
    hbranch.mono (fun _ h ↦ h.1)
  have huA : ∀ᶠ mu in nhds 0,
      A mu (u mu) = sigma mu • u mu - omega mu • v mu :=
    hbranch.mono (fun _ h ↦ h.2.1)
  have hvA : ∀ᶠ mu in nhds 0,
      A mu (v mu) = omega mu • u mu + sigma mu • v mu :=
    hbranch.mono (fun _ h ↦ h.2.2.1)
  have hAeq : A =ᶠ[nhds 0] fun mu ↦
      (source.hopfCharacteristic.linearization mu).toLin'.toContinuousLinearMap := by
    have hglobal : parameterizedStateFDeriv
        (globalCenteredAnalyticHopfField source.hopfFamily) =ᶠ[nhds 0]
        parameterizedStateFDeriv
          (centeredAnalyticHopfField source.hopfFamily) :=
      eventuallyEq_parameterizedStateFDeriv_of_eventuallyEq
        (globalCenteredAnalyticHopfField source.hopfFamily)
        (centeredAnalyticHopfField source.hopfFamily)
        (globalCenteredAnalyticHopfField_eventuallyEq source.hopfFamily)
    exact hglobal.trans (by
      simpa only using
        source.hopfCharacteristic.stateDerivative_eventuallyEq)
  have huMatrix : ∀ᶠ mu in nhds 0,
      (source.hopfCharacteristic.linearization mu).mulVec (u mu) =
        sigma mu • u mu - omega mu • v mu := by
    filter_upwards [hAeq, huA] with mu hAmu humu
    rw [hAmu] at humu
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
      using humu
  have hvMatrix : ∀ᶠ mu in nhds 0,
      (source.hopfCharacteristic.linearization mu).mulVec (v mu) =
        omega mu • u mu + sigma mu • v mu := by
    filter_upwards [hAeq, hvA] with mu hAmu hvmu
    rw [hAmu] at hvmu
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
      using hvmu
  have hb : ∀ᶠ mu in nhds 0,
      omega mu * (2 * sigma mu - 1) ≠ 0 := by
    have hcont : ContinuousAt
        (fun mu ↦ omega mu * (2 * sigma mu - 1)) 0 :=
      homega.continuousAt.mul
        ((hsigma.continuousAt.const_mul 2).sub continuousAt_const)
    apply hcont.eventually_ne
    rw [hsigma₀, homega₀]
    simpa using source.hopfFamily.linearData.frequency_pos.ne'
  have hformula := scalarHopfFunctional_comp_eventuallyEq_crossingExpression
    source.hopfCharacteristic.linearization
    source.hopfCharacteristic.thetaTrace
    source.hopfCharacteristic.thetaConstant sigma omega u v
    source.hopfCharacteristic.characteristic_eventuallyEq hb hnonzeroNear
      huMatrix hvMatrix
  let H : ℝ → ℝ := fun mu ↦ scalarHopfFunctionalFromTheta
    (source.hopfCharacteristic.thetaTrace mu)
    (source.hopfCharacteristic.thetaConstant mu)
  have hdsigmaEq : dsigma =
      -deriv H 0 /
        (1 + 4 * source.hopfFamily.linearData.frequency ^ 2) := by
    exact realHopfSpectral_realPartDeriv_eq_crossingQuotient
      H sigma omega source.hopfFamily.linearData.frequency
      (deriv H 0) dsigma domega
      (source.hopfCharacteristic.functional_analyticAt.differentiableAt.hasDerivAt)
      hsigma homega hsigma₀ homega₀
      (by simpa only [H] using hformula)
  have hHderiv : deriv H 0 ≠ 0 := by
    simpa only [H] using source.hopfCharacteristic.functional_deriv_ne_zero
  have hdsigmaNe : dsigma ≠ 0 := by
    rw [hdsigmaEq]
    exact div_ne_zero (neg_ne_zero.mpr hHderiv) (by positivity)
  exact ⟨⟨u₀, v₀, hnonzero, hvisible', hvVisible, hu₀, hv₀,
    sigma, omega, u, v, dsigma, domega, du, dv,
    hsigma₀, homega₀, hu₀fun, hv₀fun,
    hsigma, homega, huDeriv, hvDeriv,
    hnonzeroNear, (by simpa only [A] using huA),
    (by simpa only [A] using hvA), hdsigmaNe⟩⟩

-- Adapted from ProofProject.SpectralHopfShootingInvertibility.
theorem SignedHopfBranchData.amplitudeDividedShooting_isInvertible
    {r : ℕ} {source : SignedHopfFamily r}
    (b : SignedHopfBranchData source) :
    let G := signedCenteredField source
    let hG := signedCenteredField_contDiff_two source
    let hzero : G (0, 0) = 0 :=
      signedCenteredField_zero source 0
    let T := hopfBasePeriod source.hopfFamily.linearData.frequency
    (fderiv ℝ
        (amplitudeDividedEquation
          (hopfShootingRaw G hG hzero T b.v₀
            (finitePiDotSL b.u₀) (finitePiDotSL b.v₀)))
        (0, (((0, T), 0) :
          HopfShootingUnknown (Fin (r + 3) → ℝ))) ∘L
      ContinuousLinearMap.inr ℝ ℝ
        (HopfShootingUnknown (Fin (r + 3) → ℝ))).IsInvertible := by
  dsimp only
  let G := signedCenteredField source
  let hG : ContDiff ℝ 2 G :=
    signedCenteredField_contDiff_two source
  let hzero : G (0, 0) = 0 := by simp [G]
  let omega₀ := source.hopfFamily.linearData.frequency
  let T := hopfBasePeriod omega₀
  let R := fullStepReturnLinearization G hG hzero T
  let K := fullStepReturnParameterLinearization G hG hzero T b.v₀
  have homegaPos : 0 < omega₀ := source.hopfFamily.linearData.frequency_pos
  have homegaNe : omega₀ ≠ 0 := homegaPos.ne'
  have hangle : omega₀ * T = 2 * Real.pi := by
    dsimp [T, hopfBasePeriod]
    field_simp
  have hcos : Real.cos (omega₀ * T) = 1 := by
    rw [hangle]
    simp
  have hsin : Real.sin (omega₀ * T) = 0 := by
    rw [hangle]
    simp
  have hT : T ≠ 0 := by
    dsimp [T, hopfBasePeriod]
    exact div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) homegaNe
  have hface : ∀ mu : ℝ, G (mu, 0) = 0 := by
    intro mu
    simp [G]
  have huField₀ :
      fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 b.u₀ =
        -(omega₀ • b.v₀) := by
    rw [show fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 =
      source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap by
        simpa only [G] using
          signedCenteredField_state_fderiv source]
    change source.hopfFamily.linearData.linearization.mulVec b.u₀ = _
    simpa only [omega₀, neg_smul] using b.base_u_equation
  have hvField₀ :
      fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 b.v₀ =
        omega₀ • b.u₀ := by
    rw [show fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 =
      source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap by
        simpa only [G] using
          signedCenteredField_state_fderiv source]
    change source.hopfFamily.linearData.linearization.mulVec b.v₀ = _
    simpa only [omega₀] using b.base_v_equation
  have hpairs : ∀ᶠ mu in nhds 0,
      fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (mu, x)) 0 (b.u mu) =
          b.sigma mu • b.u mu - b.omega mu • b.v mu ∧
      fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (mu, x)) 0 (b.v mu) =
          b.omega mu • b.u mu + b.sigma mu • b.v mu := by
    filter_upwards [b.u_eventually_eigenpair,
      b.v_eventually_eigenpair] with mu hu hv
    constructor
    · simpa only [G, signedStateOperators,
        parameterizedStateFDeriv] using hu
    · simpa only [G, signedStateOperators,
        parameterizedStateFDeriv] using hv
  have hKparameter :
      K (1, 0) =
        (T * b.dsigma) • b.v₀ + (T * b.domega) • b.u₀ -
          (R - 1) b.dv := by
    exact fullStepReturnParameterLinearization_parameter_eq_hopfDrift_sub_range
      G hG hzero T hface b.sigma b.omega b.u b.v b.u₀ b.v₀
      b.du b.dv b.dsigma b.domega omega₀
      b.sigma_hasDerivAt b.omega_hasDerivAt
      b.u_hasDerivAt b.v_hasDerivAt
      b.sigma_zero b.omega_zero b.u_zero b.v_zero hcos hsin
      (hpairs.mono fun _ h ↦ h.1) (hpairs.mono fun _ h ↦ h.2)
  have hKperiod : K (0, 1) = omega₀ • b.u₀ := by
    exact fullStepReturnParameterLinearization_period_eq_hopfFirst
      G hG hzero T omega₀ hface b.u₀ b.v₀ huField₀ hvField₀ hcos hsin
  have hRsource : R = signedFullReturn source := by rfl
  have hplane : HopfPlaneCoefficientsSeparateRange R b.u₀ b.v₀ := by
    rw [hRsource]
    exact source.hopfPlaneCoefficientsSeparateRange
      b.u₀ b.v₀ b.base_nonzero b.base_u_equation b.base_v_equation
  have hKtransverse : HopfParameterColumnsTransverse R K :=
    hopfParameterColumnsTransverse_of_realCrossing
      R K b.u₀ b.v₀ b.dv T b.dsigma b.domega omega₀
      hKparameter hKperiod hplane hT b.dsigma_ne_zero homegaNe
  have hgauges : HopfGaugesSeparateFixedSpace R
      (finitePiDotSL b.u₀) (finitePiDotSL b.v₀) := by
    rw [hRsource]
    exact source.hopfGaugesSeparate_of_realHopfPair
      b.u₀ b.v₀ b.base_nonzero b.base_u_equation b.base_v_equation
  exact amplitudeDividedEquation_hopfShooting_isInvertible
    G hG hzero T b.v₀ (finitePiDotSL b.u₀) (finitePiDotSL b.v₀)
      (by simpa only [R, K] using hKtransverse)
      (by simpa only [R] using hgauges)


theorem SignedHopfFamily.exists_hopfShootingInvertibilityData
    {r : ℕ} (source : SignedHopfFamily r) :
    ∃ u v : Fin (r + 3) → ℝ,
      (u ≠ 0 ∨ v ≠ 0) ∧
      v 0 ≠ 0 ∧
      source.hopfFamily.linearData.linearization.mulVec u =
        (-source.hopfFamily.linearData.frequency) • v ∧
      source.hopfFamily.linearData.linearization.mulVec v =
        source.hopfFamily.linearData.frequency • u ∧
      let G := signedCenteredField source
      let hG := signedCenteredField_contDiff_two source
      let hzero : G (0, 0) = 0 :=
        signedCenteredField_zero source 0
      let T := hopfBasePeriod source.hopfFamily.linearData.frequency
      (fderiv ℝ
          (amplitudeDividedEquation
            (hopfShootingRaw G hG hzero T v
              (finitePiDotSL u) (finitePiDotSL v)))
          (0, (((0, T), 0) :
            HopfShootingUnknown (Fin (r + 3) → ℝ))) ∘L
        ContinuousLinearMap.inr ℝ ℝ
          (HopfShootingUnknown (Fin (r + 3) → ℝ))).IsInvertible := by
  let b := Classical.choice source.exists_centeredRealHopfBranchData
  refine ⟨b.u₀, b.v₀, b.base_nonzero, b.base_v_visible,
    b.base_u_equation, b.base_v_equation, ?_⟩
  exact b.amplitudeDividedShooting_isInvertible


theorem SignedHopfFamily.exists_genericHopfShootingBranch
    {r : ℕ} (source : SignedHopfFamily r) :
    Nonempty (GenericHopfShootingBranch
      (signedCenteredField source)
      (signedCenteredField_contDiff_two source)
      (signedCenteredField_zero source)) := by
  obtain ⟨u, v, hnonzero, _hvisible, hu, hv, hinv⟩ :=
    source.exists_hopfShootingInvertibilityData
  let G := signedCenteredField source
  let hG := signedCenteredField_contDiff_two source
  let hface : ∀ mu : ℝ, G (mu, 0) = 0 :=
    signedCenteredField_zero source
  have huField : fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 u =
      -(source.hopfFamily.linearData.frequency • v) := by
    rw [show fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 =
      source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap by
        simpa only [G] using
          signedCenteredField_state_fderiv source]
    change source.hopfFamily.linearData.linearization.mulVec u = _
    simpa only [neg_smul] using hu
  have hvField : fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 v =
      source.hopfFamily.linearData.frequency • u := by
    rw [show fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 =
      source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap by
        simpa only [G] using
          signedCenteredField_state_fderiv source]
    change source.hopfFamily.linearData.linearization.mulVec v = _
    exact hv
  exact _root_.ProofProject.exists_genericHopfShootingBranch G hG hface u v
    source.hopfFamily.linearData.frequency
    source.hopfFamily.linearData.frequency_pos huField hvField
    (finitePiDotSL u) (finitePiDotSL v)
    (by simpa only [G, hG, hface] using hinv)

-- Adapted from ProofProject.SpectralVisibleHopfShootingBranch.
theorem SignedHopfFamily.exists_visibleGenericHopfShootingBranch
    {r : ℕ} (source : SignedHopfFamily r) :
    ∃ b : GenericHopfShootingBranch
        (signedCenteredField source)
        (signedCenteredField_contDiff_two source)
        (signedCenteredField_zero source),
      b.v 0 ≠ 0 := by
  obtain ⟨u, v, hnonzero, hvVisible, hu, hv, hinv⟩ :=
    source.exists_hopfShootingInvertibilityData
  let G := signedCenteredField source
  let hG := signedCenteredField_contDiff_two source
  let hface : ∀ mu : ℝ, G (mu, 0) = 0 :=
    signedCenteredField_zero source
  have huField : fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 u =
      -(source.hopfFamily.linearData.frequency • v) := by
    rw [show fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 =
      source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap by
        simpa only [G] using
          signedCenteredField_state_fderiv source]
    change source.hopfFamily.linearData.linearization.mulVec u = _
    simpa only [neg_smul] using hu
  have hvField : fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 v =
      source.hopfFamily.linearData.frequency • u := by
    rw [show fderiv ℝ (fun x : Fin (r + 3) → ℝ ↦ G (0, x)) 0 =
      source.hopfFamily.linearData.linearization.toLin'.toContinuousLinearMap by
        simpa only [G] using
          signedCenteredField_state_fderiv source]
    change source.hopfFamily.linearData.linearization.mulVec v = _
    exact hv
  obtain ⟨b, _hbu, hbv, _hbomega⟩ :=
    exists_genericHopfShootingBranch_with_base G hG hface u v
      source.hopfFamily.linearData.frequency
      source.hopfFamily.linearData.frequency_pos huField hvField
      (finitePiDotSL u) (finitePiDotSL v)
      (by simpa only [G, hG, hface] using hinv)
  refine ⟨b, ?_⟩
  rw [hbv]
  exact hvVisible


theorem GenericHopfShootingBranch.eventually_signed_phases_distinct
    {r : ℕ} {source : SignedHopfFamily r}
    (b : GenericHopfShootingBranch
      (signedCenteredField source)
      (signedCenteredField_contDiff_two source)
      (signedCenteredField_zero source))
    (hvisible : b.v 0 ≠ 0) :
    ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      b.picardProfile rho genericHopfPhaseZero 0 ≠
        b.picardProfile rho genericHopfPhaseHalf 0 := by
  let observable : (Fin (r + 3) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) 0
  have hobservable : observable b.v ≠ 0 := by
    simpa only [observable, ContinuousLinearMap.proj_apply] using hvisible
  simpa only [observable, ContinuousLinearMap.proj_apply] using
    b.eventually_observable_phases_distinct observable hobservable


theorem GenericHopfShootingBranch.eventually_signed_field_eq_centered
    {r : ℕ} {source : SignedHopfFamily r}
    (b : GenericHopfShootingBranch
      (signedCenteredField source)
      (signedCenteredField_contDiff_two source)
      (signedCenteredField_zero source)) :
    ∀ᶠ rho in nhds 0, ∀ s : ℝ,
      signedCenteredField source
          ((b.unknown rho).1.1, extendUnitCurve (b.picardProfile rho) s) =
        centeredAnalyticHopfField source.hopfFamily
          ((b.unknown rho).1.1, extendUnitCurve (b.picardProfile rho) s) := by
  have heq := globalCenteredAnalyticHopfField_eventuallyEq source.hopfFamily
  change {p : ℝ × (Fin (r + 3) → ℝ) |
      signedCenteredField source p =
        centeredAnalyticHopfField source.hopfFamily p} ∈
    nhds ((0 : ℝ), (0 : Fin (r + 3) → ℝ)) at heq
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp heq
  have hmuTend : Tendsto (fun rho : ℝ ↦ (b.unknown rho).1.1)
      (nhds 0) (nhds 0) := by
    have hc : Continuous
        (fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) :=
      continuous_fst.comp continuous_fst
    have h := hc.continuousAt.tendsto.comp b.unknown_tendsto
    change Tendsto
      ((fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) ∘ b.unknown)
      (nhds 0) (nhds 0)
    exact h
  have hprofileZero : b.picardProfile 0 = 0 := by
    simp [GenericHopfShootingBranch.picardProfile,
      b.unknown_zero, hopfShootingPicardParameters, hopfShootingInitial]
  have hprofileTend : Tendsto b.picardProfile (nhds 0)
      (nhds (0 : C(UnitTime, Fin (r + 3) → ℝ))) := by
    have h := b.picardProfile_hasDerivAt_harmonic.continuousAt.tendsto
    simpa only [hprofileZero] using h
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hprofileBall : ∀ᶠ rho in nhds 0,
      b.picardProfile rho ∈
        Metric.ball (0 : C(UnitTime, Fin (r + 3) → ℝ)) eps :=
    hprofileTend.eventually (Metric.ball_mem_nhds _ heps)
  filter_upwards [hmuTend.eventually hU, hprofileBall]
    with rho hmu hz s
  have hcurveNorm : ‖b.picardProfile rho‖ < eps := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hpointNorm :
      ‖extendUnitCurve (b.picardProfile rho) s‖ < eps := by
    change ‖b.picardProfile rho (unitTimeProj s)‖ < eps
    exact lt_of_le_of_lt
      (ContinuousMap.norm_coe_le_norm (b.picardProfile rho) (unitTimeProj s))
      hcurveNorm
  have hstateMem : extendUnitCurve (b.picardProfile rho) s ∈ V := by
    apply hball
    simpa [Metric.mem_ball, dist_eq_norm] using hpointNorm
  exact hUV ⟨hmu, hstateMem⟩


theorem GenericHopfShootingBranch.eventually_signed_centered_picard
    {r : ℕ} {source : SignedHopfFamily r}
    (b : GenericHopfShootingBranch
      (signedCenteredField source)
      (signedCenteredField_contDiff_two source)
      (signedCenteredField_zero source)) :
    ∀ᶠ rho in nhds 0, ∀ t : UnitTime,
      b.picardProfile rho t =
        (hopfShootingPicardParameters b.v (b.unknown rho, rho)).2 +
        (hopfShootingPicardParameters b.v (b.unknown rho, rho)).1.2 •
          ∫ s in (0 : ℝ)..t.1,
            centeredAnalyticHopfField source.hopfFamily
              ((b.unknown rho).1.1,
                extendUnitCurve (b.picardProfile rho) s) := by
  let G := signedCenteredField source
  let hG := signedCenteredField_contDiff_two source
  have hagree := b.eventually_signed_field_eq_centered
  filter_upwards [b.eventually_exact_periodic, hagree]
    with rho hperiodic heq t
  let p := hopfShootingPicardParameters b.v (b.unknown rho, rho)
  have hglobal :=
    (parameterizedShortStepPicardResidual_eq_zero_iff
      G hG.continuous p.1.1 p.1.2 p.2 (b.picardProfile rho)).1
      (by simpa only [G, hG, p,
        GenericHopfShootingBranch.picardProfile] using hperiodic.1) t
  calc
    b.picardProfile rho t = p.2 + p.1.2 •
        ∫ s in (0 : ℝ)..t.1,
          G (p.1.1, extendUnitCurve (b.picardProfile rho) s) := hglobal
    _ = p.2 + p.1.2 •
        ∫ s in (0 : ℝ)..t.1,
          centeredAnalyticHopfField source.hopfFamily
            ((b.unknown rho).1.1,
              extendUnitCurve (b.picardProfile rho) s) := by
      have hmu : p.1.1 = (b.unknown rho).1.1 := by rfl
      congr 2
      apply intervalIntegral.integral_congr
      intro s _hs
      rw [hmu]
      exact heq s
    _ = _ := by rfl


structure SignedPeriodicProfile
    {r : ℕ} (source : SignedHopfFamily r) where
  branch : GenericHopfShootingBranch
    (signedCenteredField source)
    (signedCenteredField_contDiff_two source)
    (signedCenteredField_zero source)
  branch_v_visible : branch.v 0 ≠ 0
  amplitude : ℝ
  amplitude_ne_zero : amplitude ≠ 0
  orbit_parameter_mem :
    source.parameter + (branch.unknown amplitude).1.1 ∈
      source.parameterDomain
  exact_periodic :
    parameterizedShortStepPicardResidualOfContinuous
        (signedCenteredField source)
        (signedCenteredField_contDiff_two source).continuous
        (hopfShootingPicardParameters branch.v
          (branch.unknown amplitude, amplitude),
          branch.picardProfile amplitude) = 0 ∧
      shortStepEndpointEvaluation (branch.picardProfile amplitude) =
        hopfShootingInitial branch.v
          (branch.unknown amplitude, amplitude)
  recovery_phases_distinct :
    branch.picardProfile amplitude genericHopfPhaseZero 0 ≠
      branch.picardProfile amplitude genericHopfPhaseHalf 0
  centered_picard : ∀ t : UnitTime,
    branch.picardProfile amplitude t =
      (hopfShootingPicardParameters branch.v
        (branch.unknown amplitude, amplitude)).2 +
      (hopfShootingPicardParameters branch.v
        (branch.unknown amplitude, amplitude)).1.2 •
        ∫ s in (0 : ℝ)..t.1,
          centeredAnalyticHopfField source.hopfFamily
            ((branch.unknown amplitude).1.1,
              extendUnitCurve (branch.picardProfile amplitude) s)


theorem SignedHopfFamily.exists_nonconstantCenteredPeriodicProfile
    {r : ℕ} (source : SignedHopfFamily r) :
    Nonempty (SignedPeriodicProfile source) := by
  obtain ⟨b, hvisible⟩ := source.exists_visibleGenericHopfShootingBranch
  have hperiodic : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      parameterizedShortStepPicardResidualOfContinuous
          (signedCenteredField source)
          (signedCenteredField_contDiff_two source).continuous
          (hopfShootingPicardParameters b.v (b.unknown rho, rho),
            b.picardProfile rho) = 0 ∧
        shortStepEndpointEvaluation (b.picardProfile rho) =
          hopfShootingInitial b.v (b.unknown rho, rho) :=
    b.eventually_exact_periodic.filter_mono inf_le_left
  have hcentered : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      ∀ t : UnitTime,
        b.picardProfile rho t =
          (hopfShootingPicardParameters b.v (b.unknown rho, rho)).2 +
          (hopfShootingPicardParameters b.v (b.unknown rho, rho)).1.2 •
            ∫ s in (0 : ℝ)..t.1,
              centeredAnalyticHopfField source.hopfFamily
                ((b.unknown rho).1.1,
                  extendUnitCurve (b.picardProfile rho) s) :=
    b.eventually_signed_centered_picard.filter_mono inf_le_left
  have hdistinct := b.eventually_signed_phases_distinct hvisible
  have hmuTend : Tendsto (fun rho : ℝ ↦ (b.unknown rho).1.1)
      (nhds 0) (nhds 0) := by
    have hc : Continuous
        (fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) :=
      continuous_fst.comp continuous_fst
    have h := hc.continuousAt.tendsto.comp b.unknown_tendsto
    change Tendsto
      ((fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) ∘ b.unknown)
      (nhds 0) (nhds 0)
    exact h
  have hparameterTend : Tendsto
      (fun rho : ℝ ↦ source.parameter + (b.unknown rho).1.1)
      (nhds 0) (nhds source.parameter) := by
    simpa only [add_zero] using tendsto_const_nhds.add hmuTend
  have hparameter : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      source.parameter + (b.unknown rho).1.1 ∈ source.parameterDomain :=
    (hparameterTend.eventually source.parameterDomain_mem_nhds).filter_mono
      inf_le_left
  have hnonzero : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ, rho ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with rho hrho
    simpa only [mem_compl_iff, mem_singleton_iff] using hrho
  obtain ⟨rho, hperiodicAt, hdistinctAt, hcenteredAt, hrho,
      hparameterAt⟩ :=
    (hperiodic.and
      (hdistinct.and (hcentered.and (hnonzero.and hparameter)))).exists
  exact ⟨{
    branch := b
    branch_v_visible := hvisible
    amplitude := rho
    amplitude_ne_zero := hrho
    orbit_parameter_mem := hparameterAt
    exact_periodic := hperiodicAt
    recovery_phases_distinct := hdistinctAt
    centered_picard := hcenteredAt }⟩

-- Adapted from ProofProject.SpectralVisibleHopfShootingBranchLocalized.
theorem SignedHopfFamily.exists_nonconstantCenteredPeriodicProfile_in
    {r : ℕ} (source : SignedHopfFamily r)
    {U : Set ℝ} (hU : U ∈ nhds source.parameter) :
    ∃ periodic : SignedPeriodicProfile source,
      source.parameter +
          (periodic.branch.unknown periodic.amplitude).1.1 ∈ U := by
  obtain ⟨b, hvisible⟩ := source.exists_visibleGenericHopfShootingBranch
  have hperiodic : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      parameterizedShortStepPicardResidualOfContinuous
          (signedCenteredField source)
          (signedCenteredField_contDiff_two source).continuous
          (hopfShootingPicardParameters b.v (b.unknown rho, rho),
            b.picardProfile rho) = 0 ∧
        shortStepEndpointEvaluation (b.picardProfile rho) =
          hopfShootingInitial b.v (b.unknown rho, rho) :=
    b.eventually_exact_periodic.filter_mono inf_le_left
  have hcentered : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      ∀ t : UnitTime,
        b.picardProfile rho t =
          (hopfShootingPicardParameters b.v (b.unknown rho, rho)).2 +
          (hopfShootingPicardParameters b.v
            (b.unknown rho, rho)).1.2 •
            ∫ s in (0 : ℝ)..t.1,
              centeredAnalyticHopfField source.hopfFamily
                ((b.unknown rho).1.1,
                  extendUnitCurve (b.picardProfile rho) s) :=
    b.eventually_signed_centered_picard.filter_mono inf_le_left
  have hdistinct := b.eventually_signed_phases_distinct hvisible
  have hmuTend : Tendsto (fun rho : ℝ ↦ (b.unknown rho).1.1)
      (nhds 0) (nhds 0) := by
    have hc : Continuous
        (fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) :=
      continuous_fst.comp continuous_fst
    have h := hc.continuousAt.tendsto.comp b.unknown_tendsto
    change Tendsto
      ((fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) ∘
        b.unknown) (nhds 0) (nhds 0)
    exact h
  have hparameterTend : Tendsto
      (fun rho : ℝ ↦ source.parameter + (b.unknown rho).1.1)
      (nhds 0) (nhds source.parameter) := by
    simpa only [add_zero] using tendsto_const_nhds.add hmuTend
  have hparameterDomain : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      source.parameter + (b.unknown rho).1.1 ∈ source.parameterDomain :=
    (hparameterTend.eventually source.parameterDomain_mem_nhds).filter_mono
      inf_le_left
  have hparameterU : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      source.parameter + (b.unknown rho).1.1 ∈ U :=
    (hparameterTend.eventually hU).filter_mono inf_le_left
  have hnonzero : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ, rho ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with rho hrho
    simpa only [mem_compl_iff, mem_singleton_iff] using hrho
  obtain ⟨rho, hperiodicAt, hdistinctAt, hcenteredAt, hrho,
      hparameterAt, hparameterUAt⟩ :=
    (hperiodic.and (hdistinct.and (hcentered.and
      (hnonzero.and (hparameterDomain.and hparameterU))))).exists
  let periodic : SignedPeriodicProfile source :=
    { branch := b
      branch_v_visible := hvisible
      amplitude := rho
      amplitude_ne_zero := hrho
      orbit_parameter_mem := hparameterAt
      exact_periodic := hperiodicAt
      recovery_phases_distinct := hdistinctAt
      centered_picard := hcenteredAt }
  exact ⟨periodic, by simpa only [periodic] using hparameterUAt⟩


theorem SignedHopfFamily.exists_nonconstantCenteredPeriodicProfile_in_tube
    {r : ℕ} (source : SignedHopfFamily r)
    {U : Set ℝ} (hU : U ∈ nhds source.parameter)
    {V : Set (Fin (r + 3) → ℝ)}
    (hV : V ∈ nhds
      (source.hopfFamily.equilibrium source.parameter)) :
    ∃ periodic : SignedPeriodicProfile source,
      source.parameter +
          (periodic.branch.unknown periodic.amplitude).1.1 ∈ U ∧
      0 < (periodic.branch.unknown periodic.amplitude).1.2 ∧
      ∀ t : ℝ,
        source.hopfFamily.equilibrium
              (source.parameter +
                (periodic.branch.unknown periodic.amplitude).1.1) +
            periodicUnitCurveExtension
              (periodic.branch.picardProfile periodic.amplitude) t ∈ V := by
  obtain ⟨b, hvisible⟩ := source.exists_visibleGenericHopfShootingBranch
  have hperiodic : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      parameterizedShortStepPicardResidualOfContinuous
          (signedCenteredField source)
          (signedCenteredField_contDiff_two source).continuous
          (hopfShootingPicardParameters b.v (b.unknown rho, rho),
            b.picardProfile rho) = 0 ∧
        shortStepEndpointEvaluation (b.picardProfile rho) =
          hopfShootingInitial b.v (b.unknown rho, rho) :=
    b.eventually_exact_periodic.filter_mono inf_le_left
  have hcentered : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      ∀ t : UnitTime,
        b.picardProfile rho t =
          (hopfShootingPicardParameters b.v (b.unknown rho, rho)).2 +
          (hopfShootingPicardParameters b.v
            (b.unknown rho, rho)).1.2 •
            ∫ s in (0 : ℝ)..t.1,
              centeredAnalyticHopfField source.hopfFamily
                ((b.unknown rho).1.1,
                  extendUnitCurve (b.picardProfile rho) s) :=
    b.eventually_signed_centered_picard.filter_mono inf_le_left
  have hdistinct := b.eventually_signed_phases_distinct hvisible
  have hmuTend : Tendsto (fun rho : ℝ ↦ (b.unknown rho).1.1)
      (nhds 0) (nhds 0) := by
    have hc : Continuous
        (fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) :=
      continuous_fst.comp continuous_fst
    have h := hc.continuousAt.tendsto.comp b.unknown_tendsto
    change Tendsto
      ((fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.1) ∘
        b.unknown) (nhds 0) (nhds 0)
    exact h
  let qCurve : ℝ → ℝ := fun rho ↦
    source.parameter + (b.unknown rho).1.1
  have hqTend : Tendsto qCurve (nhds 0) (nhds source.parameter) := by
    simpa only [qCurve, add_zero] using tendsto_const_nhds.add hmuTend
  have hparameterDomain : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      qCurve rho ∈ source.parameterDomain :=
    (hqTend.eventually source.parameterDomain_mem_nhds).filter_mono inf_le_left
  have hparameterU : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      qCurve rho ∈ U :=
    (hqTend.eventually hU).filter_mono inf_le_left
  have htimeTend : Tendsto (fun rho : ℝ ↦ (b.unknown rho).1.2)
      (nhds 0) (nhds (hopfBasePeriod b.omega)) := by
    have hc : Continuous
        (fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.2) :=
      continuous_snd.comp continuous_fst
    have h := hc.continuousAt.tendsto.comp b.unknown_tendsto
    change Tendsto
      ((fun w : HopfShootingUnknown (Fin (r + 3) → ℝ) ↦ w.1.2) ∘
        b.unknown) (nhds 0) (nhds (hopfBasePeriod b.omega))
    exact h
  have htimeBase : 0 < hopfBasePeriod b.omega := by
    unfold hopfBasePeriod
    exact div_pos (mul_pos (by norm_num) Real.pi_pos) b.omega_pos
  have htimePos : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      0 < (b.unknown rho).1.2 :=
    (htimeTend.eventually (Ioi_mem_nhds htimeBase)).filter_mono inf_le_left
  have hequilibrium : AnalyticAt ℝ
      (source.hopfFamily.equilibrium) source.parameter := by
    simpa [SignedHopfFamily.parameter] using
      source.hopfFamily.equilibrium_analyticAt
  have heqTend : Tendsto
      (fun rho ↦ source.hopfFamily.equilibrium (qCurve rho))
      (nhds 0)
      (nhds (source.hopfFamily.equilibrium source.parameter)) :=
    hequilibrium.continuousAt.tendsto.comp hqTend
  have hprofileZero : b.picardProfile 0 = 0 := by
    simp [GenericHopfShootingBranch.picardProfile,
      b.unknown_zero, hopfShootingPicardParameters, hopfShootingInitial]
  have hprofileTend : Tendsto b.picardProfile (nhds 0)
      (nhds (0 : C(UnitTime, Fin (r + 3) → ℝ))) := by
    have h := b.picardProfile_hasDerivAt_harmonic.continuousAt.tendsto
    simpa only [hprofileZero] using h
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hhalf : 0 < eps / 2 := half_pos heps
  have heqBall : ∀ᶠ rho in nhds 0,
      source.hopfFamily.equilibrium (qCurve rho) ∈
        Metric.ball
          (source.hopfFamily.equilibrium source.parameter)
          (eps / 2) :=
    heqTend.eventually (Metric.ball_mem_nhds _ hhalf)
  have hprofileBall : ∀ᶠ rho in nhds 0,
      b.picardProfile rho ∈
        Metric.ball (0 : C(UnitTime, Fin (r + 3) → ℝ)) (eps / 2) :=
    hprofileTend.eventually (Metric.ball_mem_nhds _ hhalf)
  have hnonzero : ∀ᶠ rho in nhdsWithin 0 ({0} : Set ℝ)ᶜ, rho ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with rho hrho
    simpa only [mem_compl_iff, mem_singleton_iff] using hrho
  obtain ⟨rho, hperiodicAt, hdistinctAt, hcenteredAt, hrho,
      hparameterAt, hparameterUAt, htimeAt, heqAt, hprofileAt⟩ :=
    (hperiodic.and (hdistinct.and (hcentered.and
      (hnonzero.and (hparameterDomain.and (hparameterU.and
        (htimePos.and ((heqBall.filter_mono inf_le_left).and
          (hprofileBall.filter_mono inf_le_left))))))))).exists
  let periodic : SignedPeriodicProfile source :=
    { branch := b
      branch_v_visible := hvisible
      amplitude := rho
      amplitude_ne_zero := hrho
      orbit_parameter_mem := hparameterAt
      exact_periodic := hperiodicAt
      recovery_phases_distinct := hdistinctAt
      centered_picard := hcenteredAt }
  refine ⟨periodic, by simpa only [periodic, qCurve] using hparameterUAt,
    by simpa only [periodic] using htimeAt, ?_⟩
  intro t
  apply hball
  have heqDist : dist
      (source.hopfFamily.equilibrium (qCurve rho))
      (source.hopfFamily.equilibrium source.parameter) <
        eps / 2 := by
    simpa only [Metric.mem_ball] using heqAt
  have hprofileNorm : ‖b.picardProfile rho‖ < eps / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hprofileAt
  have hpointNorm :
      ‖periodicUnitCurveExtension (b.picardProfile rho) t‖ < eps / 2 := by
    change ‖b.picardProfile rho (unitTimeProj (Int.fract t))‖ < eps / 2
    exact lt_of_le_of_lt
      (ContinuousMap.norm_coe_le_norm (b.picardProfile rho)
        (unitTimeProj (Int.fract t))) hprofileNorm
  have hdist : dist
      (source.hopfFamily.equilibrium (qCurve rho) +
        periodicUnitCurveExtension (b.picardProfile rho) t)
      (source.hopfFamily.equilibrium source.parameter) < eps := by
    calc
      dist
          (source.hopfFamily.equilibrium (qCurve rho) +
            periodicUnitCurveExtension (b.picardProfile rho) t)
          (source.hopfFamily.equilibrium source.parameter) ≤
          dist (source.hopfFamily.equilibrium (qCurve rho))
              (source.hopfFamily.equilibrium source.parameter) +
            ‖periodicUnitCurveExtension (b.picardProfile rho) t‖ := by
              rw [dist_eq_norm, dist_eq_norm]
              rw [show
                source.hopfFamily.equilibrium (qCurve rho) +
                      periodicUnitCurveExtension (b.picardProfile rho) t -
                    source.hopfFamily.equilibrium
                      source.parameter =
                  (source.hopfFamily.equilibrium (qCurve rho) -
                    source.hopfFamily.equilibrium
                      source.parameter) +
                    periodicUnitCurveExtension (b.picardProfile rho) t by
                      abel]
              exact norm_add_le _ _
      _ < eps / 2 + eps / 2 := add_lt_add heqDist hpointNorm
      _ = eps := by ring
  simpa only [periodic, qCurve, Metric.mem_ball] using hdist


theorem SignedHopfFamily.exists_nonconstantCenteredPeriodicProfile_timeScale_pos
    {r : ℕ} (source : SignedHopfFamily r) :
    ∃ periodic : SignedPeriodicProfile source,
      0 < (periodic.branch.unknown periodic.amplitude).1.2 := by
  obtain ⟨periodic, _hparameter, htime, _horbit⟩ :=
    source.exists_nonconstantCenteredPeriodicProfile_in_tube
      (U := Set.univ) (V := Set.univ) univ_mem univ_mem
  exact ⟨periodic, htime⟩

end
end ProofProject
