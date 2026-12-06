module

public import ProofProject.SpectralFullReturnFixedSpace

@[expose] public section


/-!
# Hopf-plane geometry of the arbitrary-restart source return

The exact fixed-space theorem and simple positive-frequency root identify
the return fixed space with the span of every nonzero real Hopf pair.  The
same coprime decomposition shows that this plane meets the range of `R-I`
only at zero, which is the quotient-space input for shooting transversality.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 4000000

/-- All source spectral factors except the pure Hopf quadratic. -/
def spectralNonHopfFactor (r : ℕ) (omega : ℝ) : ℝ[X] :=
  spectralOnePrimaryFactor r *
    (restartFourMinusOneFactor *
      (restartFourTwoFactor * restartFourShiftedHopfFactor omega))

theorem restartFourHopfFactor_coprime_spectralNonHopfFactor
    (r : ℕ) (omega : ℝ) (homega : omega ≠ 0) :
    IsCoprime (restartFourHopfFactor omega)
      (spectralNonHopfFactor r omega) := by
  have hHopfDvdAfterMinus :
      restartFourHopfFactor omega ∣ restartFourAfterMinusFactor omega := by
    refine ⟨restartFourOneFactor * restartFourTwoFactor *
      restartFourShiftedHopfFactor omega, ?_⟩
    unfold restartFourAfterMinusFactor
    ring
  have hHopfDvdAfterOne :
      restartFourHopfFactor omega ∣ restartFourAfterOneFactor omega := by
    refine ⟨restartFourTwoFactor * restartFourShiftedHopfFactor omega, ?_⟩
    unfold restartFourAfterOneFactor
    ring
  have hHopfDvdQuadratics :
      restartFourHopfFactor omega ∣ restartFourQuadraticFactors omega := by
    exact dvd_mul_right _ _
  have hMinus : IsCoprime (restartFourHopfFactor omega)
      restartFourMinusOneFactor :=
    ((restartFourMinusOneFactor_coprime_afterMinus omega).mono
      (dvd_refl _) hHopfDvdAfterMinus).symm
  have hOne : IsCoprime (restartFourHopfFactor omega)
      restartFourOneFactor :=
    ((restartFourOneFactor_coprime_afterOne omega homega).mono
      (dvd_refl _) hHopfDvdAfterOne).symm
  have hTwo : IsCoprime (restartFourHopfFactor omega)
      restartFourTwoFactor :=
    ((restartFourTwoFactor_coprime_quadratics omega).mono
      (dvd_refl _) hHopfDvdQuadratics).symm
  have hOnePower : IsCoprime (restartFourHopfFactor omega)
      (spectralOnePrimaryFactor r) := by
    unfold spectralOnePrimaryFactor
    simpa only [restartFourOneFactor] using hOne.pow_right
  unfold spectralNonHopfFactor
  exact hOnePower.mul_right
    (hMinus.mul_right
      (hTwo.mul_right
        (restartFourHopfFactor_coprime_shiftedHopfFactor omega)))

/-- The source characteristic polynomial with the pure Hopf factor first. -/
theorem SpectralElevatableHopfConfiguration.charpoly_eq_hopf_mul_nonHopf
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    source.hopfFamily.linearData.linearization.toLin'.charpoly =
      restartFourHopfFactor source.hopfFamily.linearData.frequency *
        spectralNonHopfFactor r
          source.hopfFamily.linearData.frequency := by
  rw [Matrix.charpoly_toLin', source.hopfBase_charpoly_factorization]
  unfold restartFourHopfFactor spectralNonHopfFactor
    spectralOnePrimaryFactor restartFourMinusOneFactor
    restartFourTwoFactor restartFourShiftedHopfFactor
  ring

/-- Every fixed vector belongs to the plane spanned by a supplied nonzero
real Hopf pair. -/
theorem SpectralElevatableHopfConfiguration.fullReturn_fixed_le_span_of_realHopfPair
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (u v : Fin (r + 3) → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : source.hopfFamily.linearData.linearization.mulVec u =
      (-source.hopfFamily.linearData.frequency) • v)
    (hv : source.hopfFamily.linearData.linearization.mulVec v =
      source.hopfFamily.linearData.frequency • u) :
    ∀ z : Fin (r + 3) → ℝ,
      (spectralFullReturn source - 1) z = 0 →
        z ∈ Submodule.span ℝ ({u, v} : Set (Fin (r + 3) → ℝ)) := by
  let A := source.hopfFamily.linearData.linearization
  let omega := source.hopfFamily.linearData.frequency
  have hkernel := spectralRealHopfKernel_eq_span_of_pair
    A omega source.hopfFamily.linearData.frequency_pos.ne'
      source.hopfFamily.linearData.positiveRootSimple u v hnonzero hu hv
  intro z hz
  have hzfix : spectralFullReturn source z = z := by
    change spectralFullReturn source z - z = 0 at hz
    exact sub_eq_zero.mp hz
  have hzker := (source.fullReturn_fixed_iff_hopfKernel z).mp hzfix
  have hzker' : z ∈ spectralRealHopfKernel A omega := by
    simpa only [spectralRealHopfKernel, restartFourHopfFactor,
      A, omega, LinearMap.mem_ker] using hzker
  rw [hkernel] at hzker'
  exact hzker'

/-- Euclidean dot-product gauges against any nonzero source Hopf pair
separate the complete fixed space. -/
theorem SpectralElevatableHopfConfiguration.hopfGaugesSeparate_of_realHopfPair
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (u v : Fin (r + 3) → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : source.hopfFamily.linearData.linearization.mulVec u =
      (-source.hopfFamily.linearData.frequency) • v)
    (hv : source.hopfFamily.linearData.linearization.mulVec v =
      source.hopfFamily.linearData.frequency • u) :
    HopfGaugesSeparateFixedSpace (spectralFullReturn source)
      (finitePiDotSL u) (finitePiDotSL v) := by
  apply hopfGaugesSeparateFixedSpace_finitePiDot_of_le_span_pair
  exact source.fullReturn_fixed_le_span_of_realHopfPair
    u v hnonzero hu hv

/-- The range of `R-I` is disjoint from the pure Hopf kernel. -/
theorem SpectralElevatableHopfConfiguration.fullReturn_range_sub_one_inter_hopfKernel_eq_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {y : Fin (r + 3) → ℝ}
    (hyRange : y ∈ LinearMap.range
      (spectralFullReturn source - 1).toLinearMap)
    (hyHopf : aeval source.hopfFamily.linearData.linearization.toLin'
      (restartFourHopfFactor source.hopfFamily.linearData.frequency) y = 0) :
    y = 0 := by
  let A : Module.End ℝ (Fin (r + 3) → ℝ) :=
    source.hopfFamily.linearData.linearization.toLin'
  let R := spectralFullReturn source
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
    unfold R spectralFullReturn
    apply fullStepReturnLinearization_eq_self_of_hopfQuadratic
      (omega := omega) (A := A)
    · exact source.hopfFamily.linearData.frequency_pos
    · have hsource := spectralCenteredShootingField_state_fderiv source
      have hcontinuous : LinearMap.toContinuousLinearMap A =
          (Module.End.toContinuousLinearMap (Fin (r + 3) → ℝ)) A := by
        ext z
        rfl
      simpa only [A, hcontinuous] using hsource
    · simpa only [P, restartFourHopfFactor] using hxHopf
  have hcomm : Commute R.toLinearMap A := by
    unfold R spectralFullReturn
    have hc := fullStepReturnLinearization_commute_stateDerivative
      (spectralCenteredShootingField source)
      (spectralCenteredShootingField_contDiff_two source)
      (spectralCenteredShootingField_zero source 0)
      (hopfBasePeriod omega)
    have hsource := spectralCenteredShootingField_state_fderiv source
    have hcontinuous : LinearMap.toContinuousLinearMap A =
        (Module.End.toContinuousLinearMap (Fin (r + 3) → ℝ)) A := by
      ext z
      rfl
    rw [spectralCenteredShootingField_state_fderiv source] at hc
    have hcLinear : Commute
        (fullStepReturnLinearization
          (spectralCenteredShootingField source)
          (spectralCenteredShootingField_contDiff_two source)
          (spectralCenteredShootingField_zero source 0)
          (hopfBasePeriod omega))
        (LinearMap.toContinuousLinearMap A) := by
      simpa only [A] using hc
    have hc' : Commute
        (fullStepReturnLinearization
          (spectralCenteredShootingField source)
          (spectralCenteredShootingField_contDiff_two source)
          (spectralCenteredShootingField_zero source 0)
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

/-- The preceding intersection statement in submodule-disjoint form. -/
theorem SpectralElevatableHopfConfiguration.fullReturn_range_sub_one_disjoint_hopfKernel
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Disjoint
      (LinearMap.range (spectralFullReturn source - 1).toLinearMap)
      (LinearMap.ker
        (aeval source.hopfFamily.linearData.linearization.toLin'
          (restartFourHopfFactor source.hopfFamily.linearData.frequency))) := by
  rw [Submodule.disjoint_def]
  intro y hyRange hyHopf
  exact source.fullReturn_range_sub_one_inter_hopfKernel_eq_zero
    hyRange hyHopf

/-- Any nonzero real Hopf pair has coefficientwise separation from the
range of `R-I`. -/
theorem SpectralElevatableHopfConfiguration.hopfPlaneCoefficientsSeparateRange
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (u v : Fin (r + 3) → ℝ)
    (hnonzero : u ≠ 0 ∨ v ≠ 0)
    (hu : source.hopfFamily.linearData.linearization.mulVec u =
      (-source.hopfFamily.linearData.frequency) • v)
    (hv : source.hopfFamily.linearData.linearization.mulVec v =
      source.hopfFamily.linearData.frequency • u) :
    HopfPlaneCoefficientsSeparateRange (spectralFullReturn source) u v := by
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

end

end ProofProject
