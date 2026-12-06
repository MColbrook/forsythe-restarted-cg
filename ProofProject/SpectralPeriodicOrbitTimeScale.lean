module

public import ProofProject.SpectralPeriodicOrbitDynamics
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section


/-!
# Nonzero physical period of a shooting profile

The selected shooting profile has two distinct recovery phases. Hence its
physical time scale cannot vanish: at zero time scale the Picard identity
would make the whole normalized profile constant.
-/

namespace ProofProject

noncomputable section

/-- A nonconstant shooting profile has nonzero physical
time scale. -/
theorem SpectralNonconstantCenteredPeriodicProfile.orbitTimeScale_ne_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source) :
    periodic.orbitTimeScale ≠ 0 := by
  intro htime
  change (periodic.branch.unknown periodic.amplitude).1.2 = 0 at htime
  apply periodic.recovery_phases_distinct
  rw [periodic.centered_picard genericHopfPhaseZero,
    periodic.centered_picard genericHopfPhaseHalf]
  simp only [hopfShootingPicardParameters]
  rw [htime]
  simp

/-- Rescaling by the nonzero physical period identifies the normalized unit
curve with the absolute physical orbit. -/
theorem SpectralNonconstantCenteredPeriodicProfile.physicalOrbitProfile_timeScale_mul
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    (t : ℝ) :
    periodic.physicalOrbitProfile (periodic.orbitTimeScale * t) =
      source.germ.equilibrium source.restart_ge_two periodic.orbitParameter +
        periodicUnitCurveExtension
          (periodic.branch.picardProfile periodic.amplitude) t := by
  unfold SpectralNonconstantCenteredPeriodicProfile.physicalOrbitProfile
    SpectralNonconstantCenteredPeriodicProfile.physicalCenteredProfile
    periodicUnitCurveExtensionAtPeriod
  rw [mul_div_cancel_left₀ t periodic.orbitTimeScale_ne_zero]

/-- A continuous nonconstant periodic orbit lying in an open set has one
positive uniform additive tube contained in that set. -/
theorem SpectralNonconstantCenteredPeriodicProfile.exists_orbitTubeRadius
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (periodic : SpectralNonconstantCenteredPeriodicProfile source)
    {V : Set (Fin (r + 3) → ℝ)} (hV : IsOpen V)
    (horbit : ∀ t : ℝ, periodic.physicalOrbitProfile t ∈ V) :
    ∃ radius : ℝ, 0 < radius ∧
      ∀ t : ℝ, ∀ x : Fin (r + 3) → ℝ, ‖x‖ ≤ radius →
        periodic.physicalOrbitProfile t + x ∈ V := by
  have hcompact : IsCompact (Set.range periodic.physicalOrbitProfile) :=
    periodic.physicalOrbitProfile_periodic.compact_of_continuous
      periodic.orbitTimeScale_ne_zero
      periodic.physicalOrbitProfile_continuous
  have hsubset : Set.range periodic.physicalOrbitProfile ⊆ V := by
    rintro _ ⟨t, rfl⟩
    exact horbit t
  obtain ⟨radius, hradius, htube⟩ :=
    hcompact.exists_cthickening_subset_open hV hsubset
  refine ⟨radius, hradius, ?_⟩
  intro t x hx
  apply htube
  apply Metric.mem_cthickening_of_dist_le
    (periodic.physicalOrbitProfile t + x)
    (periodic.physicalOrbitProfile t) radius
    (Set.range periodic.physicalOrbitProfile) ⟨t, rfl⟩
  simpa [dist_eq_norm] using hx

end

end ProofProject
