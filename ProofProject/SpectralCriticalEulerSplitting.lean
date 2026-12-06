module

public import ProofProject.SpectralUnitSemisimplicity
public import ProofProject.SpectralFullReturnFixedSpace
public import ProofProject.CriticalEulerSpectralSplitting
public import ProofProject.CoprimePolynomialProjection

@[expose] public section


/-!
# Critical Euler spectral splitting

The five source primary blocks are separated successively by four binary
Bezout splittings. This avoids choosing eigenvectors and works uniformly
with the growing semisimple unit block.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 4000000

local notation "SourceState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))

abbrev spectralCriticalEnd
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Module.End ℝ (SourceState r) :=
  source.hopfFamily.linearData.linearization.toLin'

/-- The source critical Jacobian as a continuous linear map. -/
def spectralCriticalJacobianCLM
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    SourceState r →L[ℝ] SourceState r :=
  LinearMap.toContinuousLinearMap (spectralCriticalEnd source)

private theorem spectral_charpoly_kills
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : SourceState r) :
    aeval (spectralCriticalEnd source)
      (spectralOnePrimaryFactor r *
        spectralAfterOnePrimaryFactor
          source.hopfFamily.linearData.frequency) x = 0 := by
  rw [← show (spectralCriticalEnd source).charpoly =
      spectralOnePrimaryFactor r *
        spectralAfterOnePrimaryFactor
          source.hopfFamily.linearData.frequency by
    rw [Matrix.charpoly_toLin', source.hopfBase_charpoly_factorization]
    unfold spectralOnePrimaryFactor
      spectralAfterOnePrimaryFactor
      restartFourMinusOneFactor restartFourTwoFactor
      restartFourHopfFactor restartFourShiftedHopfFactor
    ring]
  rw [LinearMap.aeval_self_charpoly]
  rfl

def spectralAfterOneProjection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    SourceState r →L[ℝ] SourceState r :=
  coprimeComplementProjectionCLM (spectralCriticalEnd source)
    (spectralOnePrimaryFactor_coprime_after r
      source.hopfFamily.linearData.frequency
      source.hopfFamily.linearData.frequency_pos.ne')

/-- Projection onto the semisimple unit primary block. -/
def spectralOneProjection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    SourceState r →L[ℝ] SourceState r :=
  coprimeKernelProjectionCLM (spectralCriticalEnd source)
    (spectralOnePrimaryFactor_coprime_after r
      source.hopfFamily.linearData.frequency
      source.hopfFamily.linearData.frequency_pos.ne')

def spectralAfterMinusProjection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    SourceState r →L[ℝ] SourceState r :=
  (coprimeComplementProjectionCLM (spectralCriticalEnd source)
    (spectralMinusOneFactor_coprime_afterMinus
      source.hopfFamily.linearData.frequency)).comp
        (spectralAfterOneProjection source)

/-- Projection onto the `-1` primary block. -/
def spectralMinusProjection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    SourceState r →L[ℝ] SourceState r :=
  (coprimeKernelProjectionCLM (spectralCriticalEnd source)
    (spectralMinusOneFactor_coprime_afterMinus
      source.hopfFamily.linearData.frequency)).comp
        (spectralAfterOneProjection source)

def spectralQuadraticProjection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    SourceState r →L[ℝ] SourceState r :=
  (coprimeComplementProjectionCLM (spectralCriticalEnd source)
    (restartFourTwoFactor_coprime_quadratics
      source.hopfFamily.linearData.frequency)).comp
        (spectralAfterMinusProjection source)

/-- Projection onto the real eigenvalue-two primary block. -/
def spectralTwoProjection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    SourceState r →L[ℝ] SourceState r :=
  (coprimeKernelProjectionCLM (spectralCriticalEnd source)
    (restartFourTwoFactor_coprime_quadratics
      source.hopfFamily.linearData.frequency)).comp
        (spectralAfterMinusProjection source)

/-- Projection onto the pure Hopf quadratic block. -/
def spectralHopfProjection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    SourceState r →L[ℝ] SourceState r :=
  (coprimeKernelProjectionCLM (spectralCriticalEnd source)
    (restartFourHopfFactor_coprime_shiftedHopfFactor
      source.hopfFamily.linearData.frequency)).comp
        (spectralQuadraticProjection source)

/-- Projection onto the real-part-one Hopf quadratic block. -/
def spectralShiftedHopfProjection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    SourceState r →L[ℝ] SourceState r :=
  (coprimeComplementProjectionCLM (spectralCriticalEnd source)
    (restartFourHopfFactor_coprime_shiftedHopfFactor
      source.hopfFamily.linearData.frequency)).comp
        (spectralQuadraticProjection source)

private theorem spectralAfterOneProjection_factor_kills
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : SourceState r) :
    aeval (spectralCriticalEnd source)
      (spectralAfterOnePrimaryFactor
        source.hopfFamily.linearData.frequency)
      (spectralAfterOneProjection source x) = 0 := by
  apply coprimeComplementProjectionEnd_mem_kernel
    (spectralCriticalEnd source)
    (spectralOnePrimaryFactor_coprime_after r
      source.hopfFamily.linearData.frequency
      source.hopfFamily.linearData.frequency_pos.ne')
  exact spectral_charpoly_kills source x

theorem spectralOneProjection_factor_kills
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : SourceState r) :
    aeval (spectralCriticalEnd source)
      (spectralOnePrimaryFactor r)
      (spectralOneProjection source x) = 0 := by
  apply coprimeKernelProjectionEnd_mem_kernel
    (spectralCriticalEnd source)
    (spectralOnePrimaryFactor_coprime_after r
      source.hopfFamily.linearData.frequency
      source.hopfFamily.linearData.frequency_pos.ne')
  exact spectral_charpoly_kills source x

private theorem spectralAfterMinusProjection_factor_kills
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : SourceState r) :
    aeval (spectralCriticalEnd source)
      (spectralAfterMinusFactor
        source.hopfFamily.linearData.frequency)
      (spectralAfterMinusProjection source x) = 0 := by
  apply coprimeComplementProjectionEnd_mem_kernel
    (spectralCriticalEnd source)
    (spectralMinusOneFactor_coprime_afterMinus
      source.hopfFamily.linearData.frequency)
  have h := spectralAfterOneProjection_factor_kills source x
  rw [show spectralAfterOnePrimaryFactor
      source.hopfFamily.linearData.frequency =
        restartFourMinusOneFactor * spectralAfterMinusFactor
          source.hopfFamily.linearData.frequency by rfl] at h
  exact h

theorem spectralMinusProjection_factor_kills
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : SourceState r) :
    aeval (spectralCriticalEnd source) restartFourMinusOneFactor
      (spectralMinusProjection source x) = 0 := by
  apply coprimeKernelProjectionEnd_mem_kernel
    (spectralCriticalEnd source)
    (spectralMinusOneFactor_coprime_afterMinus
      source.hopfFamily.linearData.frequency)
  have h := spectralAfterOneProjection_factor_kills source x
  rw [show spectralAfterOnePrimaryFactor
      source.hopfFamily.linearData.frequency =
        restartFourMinusOneFactor * spectralAfterMinusFactor
          source.hopfFamily.linearData.frequency by rfl] at h
  exact h

private theorem spectralQuadraticProjection_factor_kills
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : SourceState r) :
    aeval (spectralCriticalEnd source)
      (restartFourQuadraticFactors
        source.hopfFamily.linearData.frequency)
      (spectralQuadraticProjection source x) = 0 := by
  apply coprimeComplementProjectionEnd_mem_kernel
    (spectralCriticalEnd source)
    (restartFourTwoFactor_coprime_quadratics
      source.hopfFamily.linearData.frequency)
  have h := spectralAfterMinusProjection_factor_kills source x
  rw [show spectralAfterMinusFactor
      source.hopfFamily.linearData.frequency =
        restartFourTwoFactor * restartFourQuadraticFactors
          source.hopfFamily.linearData.frequency by rfl] at h
  exact h

theorem spectralTwoProjection_factor_kills
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : SourceState r) :
    aeval (spectralCriticalEnd source) restartFourTwoFactor
      (spectralTwoProjection source x) = 0 := by
  apply coprimeKernelProjectionEnd_mem_kernel
    (spectralCriticalEnd source)
    (restartFourTwoFactor_coprime_quadratics
      source.hopfFamily.linearData.frequency)
  have h := spectralAfterMinusProjection_factor_kills source x
  rw [show spectralAfterMinusFactor
      source.hopfFamily.linearData.frequency =
        restartFourTwoFactor * restartFourQuadraticFactors
          source.hopfFamily.linearData.frequency by rfl] at h
  exact h

theorem spectralHopfProjection_factor_kills
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : SourceState r) :
    aeval (spectralCriticalEnd source)
      (restartFourHopfFactor source.hopfFamily.linearData.frequency)
      (spectralHopfProjection source x) = 0 := by
  apply coprimeKernelProjectionEnd_mem_kernel
    (spectralCriticalEnd source)
    (restartFourHopfFactor_coprime_shiftedHopfFactor
      source.hopfFamily.linearData.frequency)
  have h := spectralQuadraticProjection_factor_kills source x
  rw [show restartFourQuadraticFactors
      source.hopfFamily.linearData.frequency =
        restartFourHopfFactor source.hopfFamily.linearData.frequency *
          restartFourShiftedHopfFactor
            source.hopfFamily.linearData.frequency by rfl] at h
  exact h

theorem spectralShiftedHopfProjection_factor_kills
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : SourceState r) :
    aeval (spectralCriticalEnd source)
      (restartFourShiftedHopfFactor source.hopfFamily.linearData.frequency)
      (spectralShiftedHopfProjection source x) = 0 := by
  apply coprimeComplementProjectionEnd_mem_kernel
    (spectralCriticalEnd source)
    (restartFourHopfFactor_coprime_shiftedHopfFactor
      source.hopfFamily.linearData.frequency)
  have h := spectralQuadraticProjection_factor_kills source x
  rw [show restartFourQuadraticFactors
      source.hopfFamily.linearData.frequency =
        restartFourHopfFactor source.hopfFamily.linearData.frequency *
          restartFourShiftedHopfFactor
            source.hopfFamily.linearData.frequency by rfl] at h
  exact h

/-- The successive binary splittings telescope to the identity. -/
theorem spectral_primaryProjections_sum
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    spectralMinusProjection source + spectralOneProjection source +
        spectralTwoProjection source + spectralHopfProjection source +
        spectralShiftedHopfProjection source = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  let A := spectralCriticalEnd source
  let omega := source.hopfFamily.linearData.frequency
  let R1 := spectralAfterOneProjection source
  let Rm := spectralAfterMinusProjection source
  let Rq := spectralQuadraticProjection source
  have h1 := DFunLike.congr_fun (coprimeProjectionCLMs_add A
    (spectralOnePrimaryFactor_coprime_after r omega
      source.hopfFamily.linearData.frequency_pos.ne')) x
  have hm := DFunLike.congr_fun (coprimeProjectionCLMs_add A
    (spectralMinusOneFactor_coprime_afterMinus omega)) (R1 x)
  have h2 := DFunLike.congr_fun (coprimeProjectionCLMs_add A
    (restartFourTwoFactor_coprime_quadratics omega)) (Rm x)
  have hh := DFunLike.congr_fun (coprimeProjectionCLMs_add A
    (restartFourHopfFactor_coprime_shiftedHopfFactor omega)) (Rq x)
  have h1' : spectralOneProjection source x + R1 x = x := by
    simpa [A, omega, R1, spectralOneProjection,
      spectralAfterOneProjection] using h1
  have hm' : spectralMinusProjection source x + Rm x = R1 x := by
    simpa [A, omega, R1, Rm, spectralMinusProjection,
      spectralAfterMinusProjection, ContinuousLinearMap.comp_apply]
      using hm
  have h2' : spectralTwoProjection source x + Rq x = Rm x := by
    simpa [A, omega, Rm, Rq, spectralTwoProjection,
      spectralQuadraticProjection, ContinuousLinearMap.comp_apply]
      using h2
  have hh' : spectralHopfProjection source x +
      spectralShiftedHopfProjection source x = Rq x := by
    simpa [A, omega, Rq, spectralHopfProjection,
      spectralShiftedHopfProjection, ContinuousLinearMap.comp_apply]
      using hh
  change spectralMinusProjection source x +
      spectralOneProjection source x +
      spectralTwoProjection source x +
      spectralHopfProjection source x +
      spectralShiftedHopfProjection source x = x
  rw [← hh'] at h2'
  rw [← h2'] at hm'
  rw [← hm'] at h1'
  simpa only [add_assoc, add_left_comm, add_comm] using h1'

theorem spectralCriticalJacobian_comp_minusProjection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (spectralCriticalJacobianCLM source).comp
        (spectralMinusProjection source) =
      (-1 : ℝ) • spectralMinusProjection source := by
  apply ContinuousLinearMap.ext
  intro x
  have h := spectralMinusProjection_factor_kills source x
  rw [show restartFourMinusOneFactor = X - C (-1 : ℝ) by
    simp [restartFourMinusOneFactor], aeval_X_sub_C_apply] at h
  simpa only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, spectralCriticalJacobianCLM,
    LinearMap.coe_toContinuousLinearMap']
    using sub_eq_zero.mp h

theorem spectralCriticalJacobian_comp_oneProjection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (spectralCriticalJacobianCLM source).comp
        (spectralOneProjection source) =
      (1 : ℝ) • spectralOneProjection source := by
  apply ContinuousLinearMap.ext
  intro x
  have h := spectralOneProjection_factor_kills source x
  have haction := source.eq_self_of_onePrimaryFactor_kills
    (spectralOneProjection source x) (by
      simpa only [spectralOnePrimaryFactor] using h)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    spectralCriticalJacobianCLM, LinearMap.coe_toContinuousLinearMap',
    one_smul] using haction

theorem spectralCriticalJacobian_comp_twoProjection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (spectralCriticalJacobianCLM source).comp
        (spectralTwoProjection source) =
      (2 : ℝ) • spectralTwoProjection source := by
  apply ContinuousLinearMap.ext
  intro x
  have h := spectralTwoProjection_factor_kills source x
  rw [show restartFourTwoFactor = X - C (2 : ℝ) by rfl,
    aeval_X_sub_C_apply] at h
  simpa only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, spectralCriticalJacobianCLM,
    LinearMap.coe_toContinuousLinearMap']
    using sub_eq_zero.mp h

theorem spectralCriticalJacobian_sq_comp_hopfProjection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (spectralCriticalJacobianCLM source).comp
        ((spectralCriticalJacobianCLM source).comp
          (spectralHopfProjection source)) =
      -(source.hopfFamily.linearData.frequency ^ 2) •
        spectralHopfProjection source := by
  apply ContinuousLinearMap.ext
  intro x
  have h := spectralHopfProjection_factor_kills source x
  rw [show restartFourHopfFactor source.hopfFamily.linearData.frequency =
      X ^ 2 + C (source.hopfFamily.linearData.frequency ^ 2) by rfl,
    aeval_hopfQuadratic_apply] at h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, spectralCriticalJacobianCLM,
    LinearMap.coe_toContinuousLinearMap', neg_smul]
    using (eq_neg_of_add_eq_zero_left h)

theorem spectralShiftedJacobian_sq_comp_hopfProjection
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (spectralCriticalJacobianCLM source - 1).comp
        ((spectralCriticalJacobianCLM source - 1).comp
          (spectralShiftedHopfProjection source)) =
      -(source.hopfFamily.linearData.frequency ^ 2) •
        spectralShiftedHopfProjection source := by
  apply ContinuousLinearMap.ext
  intro x
  have h := spectralShiftedHopfProjection_factor_kills source x
  rw [show restartFourShiftedHopfFactor
      source.hopfFamily.linearData.frequency =
        (X - C 1) ^ 2 +
          C (source.hopfFamily.linearData.frequency ^ 2) by rfl,
    aeval_shiftedHopfQuadratic_apply] at h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, spectralCriticalJacobianCLM,
    LinearMap.coe_toContinuousLinearMap', neg_smul]
    using (eq_neg_of_add_eq_zero_left h)

/-- The source Jacobian supplies the dimension-independent five-block
Euler splitting required by exact shadowing. -/
def SpectralElevatableHopfConfiguration.criticalEulerSpectralSplitting
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    CriticalEulerSpectralSplitting (SourceState r) where
  jacobian := spectralCriticalJacobianCLM source
  frequency := source.hopfFamily.linearData.frequency
  frequency_pos := source.hopfFamily.linearData.frequency_pos
  minusProjection := spectralMinusProjection source
  oneProjection := spectralOneProjection source
  twoProjection := spectralTwoProjection source
  hopfProjection := spectralHopfProjection source
  shiftedHopfProjection := spectralShiftedHopfProjection source
  projection_sum := spectral_primaryProjections_sum source
  jacobian_comp_minus := spectralCriticalJacobian_comp_minusProjection source
  jacobian_comp_one := spectralCriticalJacobian_comp_oneProjection source
  jacobian_comp_two := spectralCriticalJacobian_comp_twoProjection source
  jacobian_sq_comp_hopf :=
    spectralCriticalJacobian_sq_comp_hopfProjection source
  shifted_jacobian_sq_comp_hopf :=
    spectralShiftedJacobian_sq_comp_hopfProjection source

end

end ProofProject
