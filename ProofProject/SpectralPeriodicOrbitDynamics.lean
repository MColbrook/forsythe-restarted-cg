module

public import ProofProject.SpectralVisibleHopfShootingBranchLocalized
public import ProofProject.PeriodicPicardCurveDynamics

@[expose] public section


/-!
# Physical dynamics of a shooting orbit

This module gives the displaced parameter and positive physical-time
reparameterization of a selected profile, and proves that the resulting
global periodic curve solves the centered shooting ODE exactly.
-/

namespace ProofProject

noncomputable section

/-- Unfold the centered Hopf germ back to the source leading field.
This equality is pointwise and does not involve the globalized shooting
representative. -/
theorem SpectralElevatableHopfConfiguration.centeredHopfField_eq_leading
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (mu : ℝ) (x : Fin (r + 3) → ℝ) :
    centeredAnalyticHopfField source.hopfFamily (mu, x) =
      scalarHopfLeadingField source.restart_ge_two
        source.P source.Q source.C0 source.germ
        (source.parameter + mu,
          source.germ.equilibrium source.restart_ge_two
              (source.parameter + mu) + x) := by
  simp only [centeredAnalyticHopfField, source.hopf_parameter,
    source.hopf_field_eq, source.hopf_equilibrium_eq]

/-- The fixed parameter of the exact map selected by a nonzero Hopf branch
member. -/
def SpectralNonconstantCenteredPeriodicProfile.orbitParameter
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source) : ℝ :=
  source.parameter +
    (periodic.branch.unknown periodic.amplitude).1.1

/-- The physical time scale selected by the shooting equation. -/
def SpectralNonconstantCenteredPeriodicProfile.orbitTimeScale
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source) : ℝ :=
  (periodic.branch.unknown periodic.amplitude).1.2

theorem SpectralNonconstantCenteredPeriodicProfile.picardProfile_endpoints_eq
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source) :
    periodic.branch.picardProfile periodic.amplitude
        ⟨0, by constructor <;> norm_num⟩ =
      periodic.branch.picardProfile periodic.amplitude
        ⟨1, by constructor <;> norm_num⟩ := by
  let b := periodic.branch
  let rho := periodic.amplitude
  let p := hopfShootingPicardParameters b.v (b.unknown rho, rho)
  have hstart := parameterizedShortStepPicardResidual_zero_initial
    (spectralCenteredShootingField source)
    (spectralCenteredShootingField_contDiff_two source).continuous
    p.1.1 p.1.2 p.2 (b.picardProfile rho)
    (by simpa only [b, rho, p] using periodic.exact_periodic.1)
  have hend := periodic.exact_periodic.2
  rw [shortStepEndpointEvaluation_apply] at hend
  exact hstart.trans hend.symm

/-- The centered shooting profile in physical time. -/
def SpectralNonconstantCenteredPeriodicProfile.physicalCenteredProfile
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (t : ℝ) : Fin (r + 3) → ℝ :=
  periodicUnitCurveExtensionAtPeriod
    (periodic.branch.picardProfile periodic.amplitude)
    periodic.orbitTimeScale t

theorem SpectralNonconstantCenteredPeriodicProfile.physicalCenteredProfile_continuous
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source) :
    Continuous periodic.physicalCenteredProfile := by
  exact periodicUnitCurveExtensionAtPeriod_continuous _ _
    periodic.picardProfile_endpoints_eq

theorem SpectralNonconstantCenteredPeriodicProfile.physicalCenteredProfile_periodic
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source) :
    Function.Periodic periodic.physicalCenteredProfile
      periodic.orbitTimeScale := by
  exact periodicUnitCurveExtensionAtPeriod_periodic _ _

/-- At a positive selected time scale, the physical centered profile solves
the global centered shooting ODE at the displaced parameter. -/
theorem SpectralNonconstantCenteredPeriodicProfile.physicalCenteredProfile_hasDerivAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (htime : 0 < periodic.orbitTimeScale) (t : ℝ) :
    HasDerivAt periodic.physicalCenteredProfile
      (spectralCenteredShootingField source
        ((periodic.branch.unknown periodic.amplitude).1.1,
          periodic.physicalCenteredProfile t)) t := by
  let b := periodic.branch
  let rho := periodic.amplitude
  let p := hopfShootingPicardParameters b.v (b.unknown rho, rho)
  let F : (Fin (r + 3) → ℝ) → (Fin (r + 3) → ℝ) :=
    fun z ↦ spectralCenteredShootingField source (p.1.1, z)
  have hF : Continuous F := by
    exact (spectralCenteredShootingField_contDiff_two source).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hpicard : ∀ u : UnitTime,
      b.picardProfile rho u = p.2 + p.1.2 •
        ∫ s in (0 : ℝ)..u.1, F (extendUnitCurve (b.picardProfile rho) s) :=
    (parameterizedShortStepPicardResidual_eq_zero_iff
      (spectralCenteredShootingField source)
      (spectralCenteredShootingField_contDiff_two source).continuous
      p.1.1 p.1.2 p.2 (b.picardProfile rho)).1
      (by simpa only [b, rho, p] using periodic.exact_periodic.1)
  have hdyn := periodicUnitCurveExtensionAtPeriod_hasDerivAt_of_picard
    F hF p.1.2 (by
      simpa only [p, b, rho, orbitTimeScale,
        hopfShootingPicardParameters] using htime.ne')
    p.2 (b.picardProfile rho) hpicard
    (by simpa only [b, rho] using periodic.picardProfile_endpoints_eq) t
  change HasDerivAt
    (periodicUnitCurveExtensionAtPeriod
      (periodic.branch.picardProfile periodic.amplitude)
      (periodic.branch.unknown periodic.amplitude).1.2)
    (spectralCenteredShootingField source
      ((periodic.branch.unknown periodic.amplitude).1.1,
        periodicUnitCurveExtensionAtPeriod
          (periodic.branch.picardProfile periodic.amplitude)
          (periodic.branch.unknown periodic.amplitude).1.2 t)) t
  simpa only [F, p, b, rho, physicalCenteredProfile, orbitTimeScale,
    hopfShootingPicardParameters] using hdyn

/-- The corresponding absolute leading orbit at the displaced parameter. -/
def SpectralNonconstantCenteredPeriodicProfile.physicalOrbitProfile
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (t : ℝ) : Fin (r + 3) → ℝ :=
  source.germ.equilibrium source.restart_ge_two periodic.orbitParameter +
    periodic.physicalCenteredProfile t

theorem SpectralNonconstantCenteredPeriodicProfile.physicalOrbitProfile_continuous
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source) :
    Continuous periodic.physicalOrbitProfile := by
  exact continuous_const.add periodic.physicalCenteredProfile_continuous

theorem SpectralNonconstantCenteredPeriodicProfile.physicalOrbitProfile_periodic
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source) :
    Function.Periodic periodic.physicalOrbitProfile
      periodic.orbitTimeScale := by
  intro t
  simp only [physicalOrbitProfile,
    periodic.physicalCenteredProfile_periodic t]

theorem SpectralNonconstantCenteredPeriodicProfile.physicalOrbitProfile_hasDerivAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (htime : 0 < periodic.orbitTimeScale) (t : ℝ) :
    HasDerivAt periodic.physicalOrbitProfile
      (spectralCenteredShootingField source
        ((periodic.branch.unknown periodic.amplitude).1.1,
          periodic.physicalCenteredProfile t)) t := by
  have h := (periodic.physicalCenteredProfile_hasDerivAt htime t).const_add
    (source.germ.equilibrium source.restart_ge_two periodic.orbitParameter)
  change HasDerivAt
    (fun s ↦ source.germ.equilibrium source.restart_ge_two
        periodic.orbitParameter + periodic.physicalCenteredProfile s) _ t
  exact h

end

end ProofProject
