module

public import ProofProject.SpectralPeriodicOrbitDynamics
public import ProofProject.SpectralAllRestartCounterexampleAssembly

@[expose] public section


/-!
# Displaced-spectrum post-Hopf realization boundary

A nonzero Hopf branch member is generally at a displaced family parameter.
Accordingly its exact weight orbit lives on the spectrum at that displaced
parameter, not on the spectrum at the Hopf point. This module gives the
boundary and converts it directly to the abstract centered
shadow used by the specified counterexample target.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

/-- A positive shift for the displaced finite spectrum. -/
def displacedFiniteSpectrumPositiveShift {ι : Type*} [Fintype ι]
    (lam : ι → ℝ) : ℝ :=
  1 + ∑ i, |lam i|

theorem add_displacedFiniteSpectrumPositiveShift_pos
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (i : ι) :
    0 < lam i + displacedFiniteSpectrumPositiveShift lam := by
  classical
  have hsingle : |lam i| ≤ ∑ j, |lam j| := by
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (lam j))
      (Finset.mem_univ i)
  have hneg : -lam i ≤ |lam i| := neg_le_abs (lam i)
  unfold displacedFiniteSpectrumPositiveShift
  linarith

/-- The selected core and external roots at an arbitrary parameter in the
retained source family. -/
def SpectralElevatableHopfConfiguration.uncastSpectrumAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) : Fin ((r + 2) + 2) → ℝ :=
  Fin.append (source.germ.coreRoot q) (source.germ.externalRoot q)

/-- The arbitrary-parameter spectrum at the specified cardinality `r + 4`. -/
def SpectralElevatableHopfConfiguration.spectrumAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) : Fin (r + 4) → ℝ :=
  source.uncastSpectrumAt q ∘ Fin.cast (by omega)

@[simp] theorem SpectralElevatableHopfConfiguration.spectrumAt_parameter
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    source.spectrumAt source.parameter = source.spectrum := by
  rfl

theorem SpectralElevatableHopfConfiguration.spectrumAt_injective
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) :
    Function.Injective (source.spectrumAt q) := by
  apply (Fin.append_injective_iff.mpr
    ⟨source.coreRoot_injective_on q hq,
      source.externalRoot_injective_on q hq,
      source.core_external_ne_on q hq⟩).comp
  exact Fin.cast_injective _

/-- The full-spectrum index of a retained core root. -/
def spectralCoreSpectrumIndex {r : ℕ} (i : Fin (r + 2)) :
    Fin (r + 4) :=
  Fin.cast (by omega) (Fin.castAdd 2 i)

theorem scalarHopfDelta_eq_lagrangeNodal
    {r : ℕ} (root : Fin (r + 2) → ℝ) :
    scalarHopfDelta (fun _ : ℝ ↦ root) 0 =
      Lagrange.nodal Finset.univ root := by
  rfl

theorem SpectralElevatableHopfConfiguration.core_Q_eval_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (i : Fin (r + 2)) :
    (source.Q q).eval (source.germ.coreRoot q i) ≠ 0 := by
  let x := source.germ.coreRoot q i
  have heval := congrArg (fun p : ℝ[X] ↦ p.eval x)
    (source.factorization_on q hq)
  have hdelta : (scalarHopfDelta source.germ.coreRoot q).eval x = 0 := by
    unfold scalarHopfDelta
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [x]
  have hprod : (source.P q).eval x * (source.Q q).eval x = source.C0 := by
    simp only [eval_sub, eval_mul, eval_C, hdelta, zero_mul] at heval
    linarith
  intro hzero
  rw [hzero, mul_zero] at hprod
  exact source.C0_pos.ne' hprod.symm

theorem SpectralElevatableHopfConfiguration.core_delta_derivative_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (i : Fin (r + 2)) :
    (scalarHopfDelta source.germ.coreRoot q).derivative.eval
      (source.germ.coreRoot q i) ≠ 0 := by
  let root := source.germ.coreRoot q
  have hnw := Lagrange.nodalWeight_ne_zero
    (source.coreRoot_injective_on q hq).injOn (Finset.mem_univ i)
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
    (s := Finset.univ) (v := root) (i := i) (Finset.mem_univ i)] at hnw
  have hpoly : scalarHopfDelta source.germ.coreRoot q =
      Lagrange.nodal Finset.univ root := by
    rfl
  rw [← hpoly] at hnw
  intro hzero
  apply hnw
  have hzero' :
      (scalarHopfDelta source.germ.coreRoot q).derivative.eval (root i) = 0 := by
    simpa only [root] using hzero
  rw [hzero', inv_zero]

/-- On every regular parameter slice, each core phase-`P` weight is an
injective affine function of the recovery root. -/
theorem SpectralElevatableHopfConfiguration.phasePWeight_injective_recovery
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q : ℝ} (hq : q ∈ source.parameterDomain) (i : Fin (r + 2)) :
    Function.Injective
      (fun a ↦ scalarHopfPhaseWeightP source.Q source.germ.coreRoot q a i) := by
  intro a b hab
  let x := source.germ.coreRoot q i
  let qx := (source.Q q).eval x
  let dx := (scalarHopfDelta source.germ.coreRoot q).derivative.eval x
  have hqx : qx ≠ 0 := by
    simpa only [qx, x] using source.core_Q_eval_ne_zero hq i
  have hdx : dx ≠ 0 := by
    simpa only [dx, x] using source.core_delta_derivative_ne_zero hq i
  change ((x - a) * qx) / dx = ((x - b) * qx) / dx at hab
  have hcross := (div_eq_div_iff hdx hdx).mp hab
  have hnum : (x - a) * qx = (x - b) * qx :=
    mul_right_cancel₀ hdx hcross
  have hsub : x - a = x - b := mul_right_cancel₀ hqx hnum
  linarith

/-- A core phase-`P` weight evaluated along the selected periodic recovery
coordinate. This is the periodic scalar profile that makes visible in
one exact weight coordinate. -/
def SpectralNonconstantCenteredPeriodicProfile.phasePWeightProfile
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (i : Fin (r + 2)) (t : ℝ) : ℝ :=
  let q := periodic.orbitParameter
  scalarHopfPhaseWeightP source.Q source.germ.coreRoot q
    (source.germ.recovery q +
      periodicUnitCurveExtension
        (periodic.branch.picardProfile periodic.amplitude) t 0) i

theorem SpectralNonconstantCenteredPeriodicProfile.phasePWeightProfile_continuous
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (i : Fin (r + 2)) :
    Continuous (periodic.phasePWeightProfile i) := by
  have hcurve : Continuous (periodicUnitCurveExtension
      (periodic.branch.picardProfile periodic.amplitude)) :=
    periodicUnitCurveExtension_continuous _
      periodic.picardProfile_endpoints_eq
  have hcoord : Continuous (fun t : ℝ ↦
      periodicUnitCurveExtension
        (periodic.branch.picardProfile periodic.amplitude) t 0) := by
    fun_prop
  unfold SpectralNonconstantCenteredPeriodicProfile.phasePWeightProfile
    scalarHopfPhaseWeightP
  dsimp only
  fun_prop

theorem SpectralNonconstantCenteredPeriodicProfile.phasePWeightProfile_periodic
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (i : Fin (r + 2)) :
    Function.Periodic (periodic.phasePWeightProfile i) 1 := by
  intro t
  unfold SpectralNonconstantCenteredPeriodicProfile.phasePWeightProfile
  dsimp only
  rw [periodicUnitCurveExtension_periodic]

theorem SpectralNonconstantCenteredPeriodicProfile.phasePWeightProfile_distinct
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (i : Fin (r + 2)) :
    periodic.phasePWeightProfile i 0 ≠
      periodic.phasePWeightProfile i (1 / 2) := by
  intro heq
  have hparameter : periodic.orbitParameter ∈ source.parameterDomain := by
    unfold SpectralNonconstantCenteredPeriodicProfile.orbitParameter
    exact periodic.orbit_parameter_mem
  have hinjective := source.phasePWeight_injective_recovery
    (q := periodic.orbitParameter) hparameter i
  have harecovery :
      source.germ.recovery periodic.orbitParameter +
          periodicUnitCurveExtension
            (periodic.branch.picardProfile periodic.amplitude) 0 0 =
        source.germ.recovery periodic.orbitParameter +
          periodicUnitCurveExtension
            (periodic.branch.picardProfile periodic.amplitude) (1 / 2) 0 := by
    apply hinjective
    simpa only [SpectralNonconstantCenteredPeriodicProfile.phasePWeightProfile]
      using heq
  have hcoordinate :
      periodicUnitCurveExtension
          (periodic.branch.picardProfile periodic.amplitude) 0 0 =
        periodicUnitCurveExtension
          (periodic.branch.picardProfile periodic.amplitude) (1 / 2) 0 :=
    add_left_cancel harecovery
  apply periodic.recovery_phases_distinct
  simpa only [periodicUnitCurveExtension_zero,
    periodicUnitCurveExtension_half, genericHopfPhaseZero,
    genericHopfPhaseHalf] using hcoordinate

/-! ## Physical-time profile

The shooting curve is parameterized on the unit interval. Its second
shooting unknown is the physical period, so must sample the curve at
`t / period`, not at unit time `t` itself. -/

/-- The visible phase-`P` coordinate along the physical-time leading
periodic orbit. -/
def SpectralNonconstantCenteredPeriodicProfile.phasePPhysicalWeightProfile
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (i : Fin (r + 2)) (t : ℝ) : ℝ :=
  periodic.phasePWeightProfile i (t / periodic.orbitTimeScale)

theorem SpectralNonconstantCenteredPeriodicProfile.phasePPhysicalWeightProfile_continuous
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (i : Fin (r + 2)) :
    Continuous (periodic.phasePPhysicalWeightProfile i) := by
  exact (periodic.phasePWeightProfile_continuous i).comp
    (continuous_id.div_const periodic.orbitTimeScale)

theorem SpectralNonconstantCenteredPeriodicProfile.phasePPhysicalWeightProfile_periodic
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (i : Fin (r + 2)) :
    Function.Periodic (periodic.phasePPhysicalWeightProfile i)
      periodic.orbitTimeScale := by
  change Function.Periodic
    (fun t : ℝ ↦ periodic.phasePWeightProfile i
      (t / periodic.orbitTimeScale)) periodic.orbitTimeScale
  simpa only [one_mul] using
    (periodic.phasePWeightProfile_periodic i).div_const
      periodic.orbitTimeScale

theorem SpectralNonconstantCenteredPeriodicProfile.phasePPhysicalWeightProfile_distinct
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (htime : 0 < periodic.orbitTimeScale) (i : Fin (r + 2)) :
    periodic.phasePPhysicalWeightProfile i 0 ≠
      periodic.phasePPhysicalWeightProfile i
        (periodic.orbitTimeScale / 2) := by
  have htime0 : periodic.orbitTimeScale ≠ 0 := ne_of_gt htime
  have hhalf :
      (periodic.orbitTimeScale / 2) / periodic.orbitTimeScale =
        (1 / 2 : ℝ) := by
    field_simp
  simpa [SpectralNonconstantCenteredPeriodicProfile.phasePPhysicalWeightProfile,
    htime0, hhalf] using periodic.phasePWeightProfile_distinct i

/-- Exact data still required after the periodic orbit: must produce an exact
two-block orbit at the displaced parameter and must identify a visible
core weight with the periodic phase-weight profile. -/
structure SpectralPostHopfExactWeightShadow
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source) where
  orbit_timeScale_pos : 0 < periodic.orbitTimeScale
  coreIndex : Fin (r + 2)
  evenWeight : ℕ → Fin (r + 4) → ℝ
  even_weight_pos : ∀ k i, 0 < evenWeight k i
  even_weight_sum : ∀ k, ∑ i, evenWeight k i = 1
  even_monic_zero_ne : ∀ k,
    (canonicalMonicPolynomial r
      (source.spectrumAt periodic.orbitParameter) (evenWeight k)).eval 0 ≠ 0
  even_factor_ne : ∀ k i,
    (canonicalResidualPolynomial r
      (source.spectrumAt periodic.orbitParameter)
      (evenWeight k)).eval
        (source.spectrumAt periodic.orbitParameter i) ≠ 0
  odd_monic_zero_ne : ∀ k,
    (canonicalMonicPolynomial r
      (source.spectrumAt periodic.orbitParameter)
      (generalSquaredWeightMap r
        (source.spectrumAt periodic.orbitParameter)
        (evenWeight k))).eval 0 ≠ 0
  odd_factor_ne : ∀ k i,
    (canonicalResidualPolynomial r
      (source.spectrumAt periodic.orbitParameter)
      (generalSquaredWeightMap r
        (source.spectrumAt periodic.orbitParameter)
        (evenWeight k))).eval
          (source.spectrumAt periodic.orbitParameter i) ≠ 0
  return_step : ∀ k,
    evenWeight (k + 1) =
      generalSquaredWeightMap r
        (source.spectrumAt periodic.orbitParameter)
        (generalSquaredWeightMap r
          (source.spectrumAt periodic.orbitParameter) (evenWeight k))
  initialIndex : ℕ
  coordinate_shadow : Tendsto
    (fun k ↦ evenWeight k (spectralCoreSpectrumIndex coreIndex) -
      periodic.phasePPhysicalWeightProfile coreIndex
        (harmonicMeshTime initialIndex k)) atTop (nhds 0)

/-- The displaced-parameter payload is already a centered
canonical periodic shadow and hence needs no identification with the
different Hopf-point spectrum. -/
def SpectralPostHopfExactWeightShadow.toCenteredCanonicalPeriodicShadow
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {periodic : SpectralNonconstantCenteredPeriodicProfile source}
    (shadow : SpectralPostHopfExactWeightShadow periodic) :
    CenteredCanonicalPeriodicShadow r where
  restart_pos := lt_of_lt_of_le (by norm_num) source.restart_ge_four
  lam := source.spectrumAt periodic.orbitParameter
  shift := displacedFiniteSpectrumPositiveShift
    (source.spectrumAt periodic.orbitParameter)
  evenWeight := shadow.evenWeight
  spectrum_injective := source.spectrumAt_injective
    (by simpa only [SpectralNonconstantCenteredPeriodicProfile.orbitParameter]
      using periodic.orbit_parameter_mem)
  shifted_spectrum_pos := add_displacedFiniteSpectrumPositiveShift_pos _
  even_weight_pos := shadow.even_weight_pos
  even_weight_sum := shadow.even_weight_sum
  even_monic_zero_ne := shadow.even_monic_zero_ne
  even_factor_ne := shadow.even_factor_ne
  odd_monic_zero_ne := shadow.odd_monic_zero_ne
  odd_factor_ne := shadow.odd_factor_ne
  return_step := shadow.return_step
  initialIndex := shadow.initialIndex
  visibleIndex := spectralCoreSpectrumIndex shadow.coreIndex
  profile := periodic.phasePPhysicalWeightProfile shadow.coreIndex
  profile_continuous :=
    periodic.phasePPhysicalWeightProfile_continuous shadow.coreIndex
  period := periodic.orbitTimeScale
  phaseA := 0
  phaseB := periodic.orbitTimeScale / 2
  period_pos := shadow.orbit_timeScale_pos
  profile_periodic :=
    periodic.phasePPhysicalWeightProfile_periodic shadow.coreIndex
  distinct_phases := periodic.phasePPhysicalWeightProfile_distinct
    shadow.orbit_timeScale_pos shadow.coreIndex
  coordinate_shadow := shadow.coordinate_shadow

/-- The exact remaining post-Hopf theorem, now stated without the erroneous
identification of the displaced spectrum with the Hopf-point spectrum. -/
abbrev SpectralPostHopfExactWeightShadowTheorem : Prop :=
  ∀ r : ℕ, 4 ≤ r →
    (source : SpectralElevatableHopfConfiguration r) →
    (periodic : SpectralNonconstantCenteredPeriodicProfile source) →
      0 < periodic.orbitTimeScale →
      Nonempty (SpectralPostHopfExactWeightShadow periodic)

/-- A uniform post-Hopf shadow theorem supplies the abstract realization
function consumed by the all-restart configuration chain. -/
def spectralConfigurationShadowRealization_of_postHopf
    (hshadow : SpectralPostHopfExactWeightShadowTheorem) :
    ForsytheConfigurationShadowRealization
      SpectralElevatableHopfConfiguration := by
  intro r hr source
  let periodic := Classical.choose
    source.exists_nonconstantCenteredPeriodicProfile_timeScale_pos
  have htime : 0 < periodic.orbitTimeScale :=
    Classical.choose_spec
      source.exists_nonconstantCenteredPeriodicProfile_timeScale_pos
  exact (Classical.choice (hshadow r hr source periodic htime)
    ).toCenteredCanonicalPeriodicShadow

/-- Endpoint with the two residual laws exposed:
one-step degree-elevation persistence and displaced-parameter shadow realization. -/
theorem counterexamples_restartLengthAtLeastFour_of_certificate_postHopfShadow
    (hcertificate : RestartFourAlgebraicHopfCertificate)
    (hpersist : SpectralElevatableHopfOneStepPersistence)
    (hshadow : SpectralPostHopfExactWeightShadowTheorem) :
    ∀ s : ℕ, 4 ≤ s → HasForsytheCounterexample s := by
  rcases hcertificate.nonempty_spectralConfiguration with ⟨hfour⟩
  exact counterexamples_restartLengthAtLeastFour_of_diagonal
    (hasDiagonalForsytheCounterexample_all_ge_four_of_configuration_chain
      hfour
      (spectralElevatableHopfConfiguration_oneStepElevation hpersist)
      (spectralConfigurationShadowRealization_of_postHopf hshadow))

end

end ProofProject
