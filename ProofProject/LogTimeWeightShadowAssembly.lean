module

public import ProofProject.SpectralRegularExactShadow
public import ProofProject.SpectralVisibleCoordinateShadow

@[expose] public section


/-!
# Exact coordinate shadow to physical weight shadow

The generic contraction theorem produces an exact orbit in the localized
coordinates. Regularity, covariance, and the fixed visible coordinate
then package that orbit directly as the displaced-spectrum weight shadow
consumed by the all-restart counterexample assembly.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

/-- The incoming weight represented by a generic exact coordinate
shadow. -/
def LogTimeExactCoordinateShadow.evenWeight
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {periodic : SpectralNonconstantCenteredPeriodicProfile source}
    {compat : TwoRestartLocalRescalingCompatibility periodic}
    (shadow : LogTimeExactCoordinateShadow compat)
    (n : ℕ) : Fin (r + 4) → ℝ :=
  compat.chart.reconstruct (shadow.initialIndex + n + 1)
    (periodicEulerShadowReference periodic.physicalOrbitProfile 0
      shadow.initialIndex n + shadow.error n)

/-- Covariance is exactly the two-block weight recurrence. -/
theorem LogTimeExactCoordinateShadow.evenWeight_return_step
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {periodic : SpectralNonconstantCenteredPeriodicProfile source}
    {compat : TwoRestartLocalRescalingCompatibility periodic}
    (shadow : LogTimeExactCoordinateShadow compat) (n : ℕ) :
    shadow.evenWeight (n + 1) =
      generalSquaredWeightMap r (source.spectrumAt periodic.orbitParameter)
        (generalSquaredWeightMap r
          (source.spectrumAt periodic.orbitParameter) (shadow.evenWeight n)) := by
  simpa only [LogTimeExactCoordinateShadow.evenWeight,
    spectralExactSquaredWeightReturn, Nat.add_assoc,
    Nat.add_left_comm, Nat.add_comm] using (shadow.weight_covariance n).symm

/-- The exact coordinate shadow, together with the already-selected positive
time scale, supplies the complete displaced-parameter payload. -/
def LogTimeExactCoordinateShadow.toPostHopfExactWeightShadow
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {periodic : SpectralNonconstantCenteredPeriodicProfile source}
    {compat : TwoRestartLocalRescalingCompatibility periodic}
    (shadow : LogTimeExactCoordinateShadow compat)
    (htime : 0 < periodic.orbitTimeScale) :
    SpectralPostHopfExactWeightShadow periodic where
  orbit_timeScale_pos := htime
  coreIndex := 0
  evenWeight := shadow.evenWeight
  even_weight_pos := by
    intro n i
    exact compat.regular_weight_tube.reconstructed_weight_pos
      (shadow.initialIndex + n + 1)
      (shadow.initialIndex_ge.trans (by omega)) _ (shadow.state_mem n) i
  even_weight_sum := by
    intro n
    exact compat.regular_weight_tube.reconstructed_weight_sum
      (shadow.initialIndex + n + 1)
      (shadow.initialIndex_ge.trans (by omega)) _ (shadow.state_mem n)
  even_monic_zero_ne := by
    intro n
    exact compat.regular_weight_tube.reconstructed_monic_zero_ne
      (shadow.initialIndex + n + 1)
      (shadow.initialIndex_ge.trans (by omega)) _ (shadow.state_mem n)
  even_factor_ne := by
    intro n i
    exact compat.regular_weight_tube.reconstructed_factor_ne
      (shadow.initialIndex + n + 1)
      (shadow.initialIndex_ge.trans (by omega)) _ (shadow.state_mem n) i
  odd_monic_zero_ne := by
    intro n
    exact compat.regular_weight_tube.returned_monic_zero_ne
      (shadow.initialIndex + n + 1)
      (shadow.initialIndex_ge.trans (by omega)) _ (shadow.state_mem n)
  odd_factor_ne := by
    intro n i
    exact compat.regular_weight_tube.returned_factor_ne
      (shadow.initialIndex + n + 1)
      (shadow.initialIndex_ge.trans (by omega)) _ (shadow.state_mem n) i
  return_step := shadow.evenWeight_return_step
  initialIndex := shadow.initialIndex
  coordinate_shadow := by
    have hvisible := compat.visible_coordinate_shadow shadow.initialIndex
      (shadow.initialIndex_ge.trans (by omega))
      shadow.error shadow.error_tendsto_zero (by
        intro n
        simpa only [periodicEulerShadowReference, add_zero] using
          shadow.state_mem n)
    simpa only [LogTimeExactCoordinateShadow.evenWeight,
      periodicEulerShadowReference, add_zero] using hvisible

end

end ProofProject
