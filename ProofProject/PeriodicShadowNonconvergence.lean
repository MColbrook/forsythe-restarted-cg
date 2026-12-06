module

public import ProofProject.GeneralSquaredWeightOrbit
public import ProofProject.HarmonicMeshTime
public import ProofProject.VanishingMeshPhase

@[expose] public section


/-!
# Nonconvergence of an orbit shadowing a periodic profile

This is the final topological step in the negative construction.  It is kept
separate from the Hopf and shadowing existence arguments: once one coordinate
shadows a continuous nonconstant periodic profile on a vanishing unbounded
time mesh, two distinct subsequential limits follow automatically.
-/

namespace ProofProject

noncomputable section

open Filter

/-- A continuous periodic scalar profile converges to the prescribed phase
along any crossing subsequence with vanishing overshoot. -/
theorem tendsto_periodic_profile_along_crossing
    {tau : ℕ → ℝ} {profile : ℝ → ℝ}
    {phase period : ℝ}
    (hprofile : Continuous profile)
    (hperiodic : Function.Periodic profile period)
    (hcross : Tendsto
      (fun m ↦ tau m - (phase + (m : ℝ) * period))
      atTop (nhds 0)) :
    Tendsto (fun m ↦ profile (tau m)) atTop (nhds (profile phase)) := by
  have hshift : Tendsto
      (fun m ↦ phase + (tau m - (phase + (m : ℝ) * period)))
      atTop (nhds phase) := by
    simpa only [add_zero] using tendsto_const_nhds.add hcross
  have hprofileShift := hprofile.continuousAt.tendsto.comp hshift
  apply hprofileShift.congr'
  exact Filter.Eventually.of_forall fun m ↦ by
    simp only [Function.comp_apply]
    calc
      profile (phase + (tau m - (phase + (m : ℝ) * period))) =
          profile (phase + (tau m - (phase + (m : ℝ) * period)) +
            (m : ℝ) * period) := ((hperiodic.nat_mul m)
              (phase + (tau m - (phase + (m : ℝ) * period)))).symm
      _ = profile (tau m) := congrArg profile (by ring)

/-- If one coordinate of a sequence shadows two different phases of a
continuous periodic profile, the full finite vector sequence cannot
converge. -/
theorem not_exists_tendsto_pi_of_periodic_coordinate_shadow
    {n : ℕ} {tau : ℕ → ℝ} {weight : ℕ → Fin n → ℝ}
    {profile : ℝ → ℝ} {i : Fin n}
    (htau_mono : Monotone tau)
    (htau_top : Tendsto tau atTop atTop)
    (hmesh : Tendsto (fun k ↦ tau (k + 1) - tau k) atTop (nhds 0))
    (hprofile : Continuous profile)
    {period phaseA phaseB : ℝ} (hperiod : 0 < period)
    (hperiodic : Function.Periodic profile period)
    (hshadow : Tendsto
      (fun k ↦ weight k i - profile (tau k)) atTop (nhds 0))
    (hphases : profile phaseA ≠ profile phaseB) :
    ¬ ∃ wStar : Fin n → ℝ, Tendsto weight atTop (nhds wStar) := by
  obtain ⟨phi, hphi, hcrossA⟩ :=
    exists_subsequence_tendsto_periodic_phase_of_vanishing_mesh
      htau_mono htau_top hmesh phaseA period hperiod
  obtain ⟨psi, hpsi, hcrossB⟩ :=
    exists_subsequence_tendsto_periodic_phase_of_vanishing_mesh
      htau_mono htau_top hmesh phaseB period hperiod
  have hprofileA : Tendsto (fun m ↦ profile (tau (phi m)))
      atTop (nhds (profile phaseA)) :=
    tendsto_periodic_profile_along_crossing hprofile hperiodic hcrossA
  have hprofileB : Tendsto (fun m ↦ profile (tau (psi m)))
      atTop (nhds (profile phaseB)) :=
    tendsto_periodic_profile_along_crossing hprofile hperiodic hcrossB
  have hweightA : Tendsto (fun m ↦ weight (phi m) i)
      atTop (nhds (profile phaseA)) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      (hshadow.comp hphi).add hprofileA
  have hweightB : Tendsto (fun m ↦ weight (psi m) i)
      atTop (nhds (profile phaseB)) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      (hshadow.comp hpsi).add hprofileB
  exact not_exists_tendsto_pi_of_two_coordinate_subsequence_limits
    hphi hpsi hweightA hweightB hphases

/-- The specialization used by harmonic-time shadowing. -/
theorem not_exists_tendsto_pi_of_harmonic_periodic_coordinate_shadow
    {n N : ℕ} {weight : ℕ → Fin n → ℝ}
    {profile : ℝ → ℝ} {i : Fin n}
    (hprofile : Continuous profile)
    {period phaseA phaseB : ℝ} (hperiod : 0 < period)
    (hperiodic : Function.Periodic profile period)
    (hshadow : Tendsto
      (fun k ↦ weight k i - profile (harmonicMeshTime N k))
      atTop (nhds 0))
    (hphases : profile phaseA ≠ profile phaseB) :
    ¬ ∃ wStar : Fin n → ℝ, Tendsto weight atTop (nhds wStar) :=
  not_exists_tendsto_pi_of_periodic_coordinate_shadow
    (harmonicMeshTime_monotone N)
    (harmonicMeshTime_tendsto_atTop N)
    (harmonicMeshTime_mesh_tendsto_zero N)
    hprofile hperiod hperiodic hshadow hphases

end

end ProofProject
