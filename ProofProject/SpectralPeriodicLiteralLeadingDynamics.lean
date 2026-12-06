module

public import ProofProject.SpectralLeadingUniformTaylorTube
public import ProofProject.SpectralPeriodicOrbitDynamics
public import ProofProject.PeriodicPicardCurveDynamics

@[expose] public section


/-!
# Leading dynamics for every periodic branch

The shooting branch carries an exact Picard equation for the local centered
germ. Along a tube on which the source leading field is analytic,
this converts to a global physical-time solution of that field.
-/

namespace ProofProject

noncomputable section

open Set intervalIntegral

local notation "SourceState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))

theorem SpectralNonconstantCenteredPeriodicProfile.hasDerivAt_literalLeading
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (htime : 0 < periodic.orbitTimeScale)
    (hanalytic : ∀ t : ℝ,
      AnalyticAt ℝ (spectralLeadingJoint source)
        (periodic.orbitParameter, periodic.physicalOrbitProfile t))
    (t : ℝ) :
    HasDerivAt periodic.physicalOrbitProfile
      (spectralLeadingJoint source
        (periodic.orbitParameter, periodic.physicalOrbitProfile t)) t := by
  let b := periodic.branch
  let rho := periodic.amplitude
  let p := hopfShootingPicardParameters b.v (b.unknown rho, rho)
  let xcurve := b.picardProfile rho
  let y : ℝ → SourceState r := periodicUnitCurveExtension xcurve
  let F : SourceState r → SourceState r := fun z ↦
    centeredAnalyticHopfField source.hopfFamily (p.1.1, z)
  have hclosed : xcurve ⟨0, by constructor <;> norm_num⟩ =
      xcurve ⟨1, by constructor <;> norm_num⟩ := by
    simpa only [xcurve, b, rho] using periodic.picardProfile_endpoints_eq
  have hpicard : ∀ u : UnitTime,
      xcurve u = p.2 + p.1.2 •
        ∫ s in (0 : ℝ)..u.1, F (extendUnitCurve xcurve s) := by
    simpa only [xcurve, F, p, b, rho, hopfShootingPicardParameters] using
      periodic.centered_picard
  have htime0 : p.1.2 ≠ 0 := by
    simpa only [p, b, rho,
      SpectralNonconstantCenteredPeriodicProfile.orbitTimeScale,
      hopfShootingPicardParameters] using htime.ne'
  have hgammaCont : Continuous periodic.physicalOrbitProfile :=
    periodic.physicalOrbitProfile_continuous
  have hjointCont : Continuous (fun s : ℝ ↦
      (periodic.orbitParameter,
        periodic.physicalOrbitProfile (p.1.2 * s))) :=
    continuous_const.prodMk
      (hgammaCont.comp (continuous_const.mul continuous_id))
  have hleadingVelocity : Continuous (fun s : ℝ ↦
      spectralLeadingJoint source
        (periodic.orbitParameter,
          periodic.physicalOrbitProfile (p.1.2 * s))) := by
    change Continuous (spectralLeadingJoint source ∘ fun s : ℝ ↦
      (periodic.orbitParameter,
        periodic.physicalOrbitProfile (p.1.2 * s)))
    rw [continuous_iff_continuousAt]
    intro s
    exact Filter.Tendsto.comp
      (hanalytic (p.1.2 * s)).continuousAt hjointCont.continuousAt
  have hperiodPhysical (s : ℝ) :
      periodic.physicalOrbitProfile (p.1.2 * s) =
        source.germ.equilibrium source.restart_ge_two
          periodic.orbitParameter + y s := by
    have hpTime : p.1.2 = periodic.orbitTimeScale := rfl
    rw [hpTime]
    simp only [SpectralNonconstantCenteredPeriodicProfile.physicalOrbitProfile,
      SpectralNonconstantCenteredPeriodicProfile.physicalCenteredProfile,
      periodicUnitCurveExtensionAtPeriod, mul_div_cancel_left₀ s htime.ne',
      y, xcurve, b, rho]
  have hvelocityEq : (fun s : ℝ ↦ F (y s)) =
      (fun s : ℝ ↦ spectralLeadingJoint source
        (periodic.orbitParameter,
          periodic.physicalOrbitProfile (p.1.2 * s))) := by
    funext s
    rw [hperiodPhysical s]
    have hq : periodic.orbitParameter = source.parameter + p.1.1 := rfl
    simp only [F, y, hq, spectralLeadingJoint]
    exact source.centeredHopfField_eq_leading p.1.1
      (periodicUnitCurveExtension xcurve s)
  have hvelocity : Continuous (fun s : ℝ ↦ F (y s)) := by
    rw [hvelocityEq]
    exact hleadingVelocity
  have hphysical' : HasDerivAt
      (periodicUnitCurveExtensionAtPeriod xcurve p.1.2)
      (F (periodicUnitCurveExtensionAtPeriod xcurve p.1.2 t)) t :=
    periodicUnitCurveExtensionAtPeriod_hasDerivAt_of_picard_of_velocity_continuous
      F p.1.2 htime0 p.2 xcurve hpicard hclosed hvelocity t
  have htranslated := hphysical'.const_add
    (source.germ.equilibrium source.restart_ge_two periodic.orbitParameter)
  have hq : periodic.orbitParameter = source.parameter + p.1.1 := rfl
  have hfield : F (periodic.physicalCenteredProfile t) =
      spectralLeadingJoint source
        (periodic.orbitParameter, periodic.physicalOrbitProfile t) := by
    rw [SpectralNonconstantCenteredPeriodicProfile.physicalOrbitProfile]
    simpa only [F, hq, spectralLeadingJoint] using
      source.centeredHopfField_eq_leading p.1.1
        (periodic.physicalCenteredProfile t)
  have horbitFun : periodic.physicalOrbitProfile =
      fun s ↦ source.germ.equilibrium source.restart_ge_two
          periodic.orbitParameter +
        periodicUnitCurveExtensionAtPeriod xcurve p.1.2 s := by
    funext s
    rfl
  have hfield' := hfield
  rw [horbitFun] at hfield'
  rw [horbitFun, ← hfield']
  simpa only [SpectralNonconstantCenteredPeriodicProfile.physicalCenteredProfile,
    xcurve, p, b, rho,
    SpectralNonconstantCenteredPeriodicProfile.orbitTimeScale,
    hopfShootingPicardParameters] using htranslated

end

end ProofProject
