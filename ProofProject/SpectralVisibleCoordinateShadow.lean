module

public import ProofProject.TwoRestartAffineCoordinateReconstruction
public import ProofProject.SpectralDisplacedShadowRealization

@[expose] public section


/-!
# Visible-coordinate convergence in the chart

The local compatibility package records an `O(1/n)` comparison between
one core weight and its fixed-sheet phase-`P` value. Exact equality
holds in the affine chart, but not in the nonlinear factor chart: off the fixed sheet the incoming phase polynomial and
remaining core mass also affect the pivot weight. The asymptotic comparison
is exactly what reconstruction of the weights needs.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

local notation "SourceState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))

/-- The recovery-coordinate error is visible linearly in every phase-`P`
weight. This elementary identity is the only algebra needed in the reconstruction of the weights. -/
theorem scalarHopfPhaseWeightP_add_sub
    {r : ℕ} (Q : ℝ → ℝ[X]) (coreRoot : ℝ → Fin (r + 2) → ℝ)
    (q a e : ℝ) (i : Fin (r + 2)) :
    scalarHopfPhaseWeightP Q coreRoot q (a + e) i -
        scalarHopfPhaseWeightP Q coreRoot q a i =
      -(e * (Q q).eval (coreRoot q i) /
        (scalarHopfDelta coreRoot q).derivative.eval (coreRoot q i)) := by
  unfold scalarHopfPhaseWeightP
  ring

/-- A vanishing state error gives the exact visible-coordinate limit required
by the reconstruction of the weights. The theorem uses the physical time profile, so its mesh agrees
definitionally with the reference orbit. -/
theorem TwoRestartLocalRescalingCompatibility.visible_coordinate_shadow
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {periodic : SpectralNonconstantCenteredPeriodicProfile source}
    (compat : TwoRestartLocalRescalingCompatibility periodic)
    (N : ℕ) (hN : compat.initialIndex ≤ N + 1)
    (error : ℕ → SourceState r)
    (herror : Tendsto error atTop (nhds 0))
    (hmem : ∀ n : ℕ,
      periodic.physicalOrbitProfile (harmonicMeshTime N n) + error n ∈
        compat.neighborhood) :
    Tendsto
      (fun n ↦
        compat.chart.reconstruct (N + n + 1)
            (periodic.physicalOrbitProfile (harmonicMeshTime N n) + error n)
            (spectralCoreSpectrumIndex
              (0 : Fin (r + 2))) -
          periodic.phasePPhysicalWeightProfile
            (0 : Fin (r + 2))
            (harmonicMeshTime N n))
      atTop (nhds 0) := by
  let i : Fin (r + 2) := 0
  have hindex (n : ℕ) : compat.initialIndex ≤ N + n + 1 := by omega
  let state : ℕ → SourceState r := fun n ↦
    periodic.physicalOrbitProfile (harmonicMeshTime N n) + error n
  let defect : ℕ → ℝ := fun n ↦
    compat.chart.reconstruct (N + n + 1) (state n)
        (spectralCoreSpectrumIndex i) -
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot
        periodic.orbitParameter (scalarHopfStateA (state n)) i
  rcases compat.regular_weight_tube.reconstructed_visible_weight_error with
    ⟨C, hC, hvisible⟩
  have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + ((N : ℝ) + 1))
      atTop atTop :=
    tendsto_atTop_add_const_right atTop ((N : ℝ) + 1)
      tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ ((N + n + 1 : ℕ) : ℝ)⁻¹)
      atTop (nhds 0) := by
    have h := tendsto_inv_atTop_zero.comp hshift
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one,
      add_assoc, add_comm, add_left_comm] using h
  have hboundTendsto : Tendsto
      (fun n : ℕ ↦ C * ((N + n + 1 : ℕ) : ℝ)⁻¹)
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hinv :
      Tendsto (fun n : ℕ ↦ C * ((N + n + 1 : ℕ) : ℝ)⁻¹)
        atTop (nhds (C * 0)))
  have hdefectAbs : Tendsto (fun n ↦ |defect n|) atTop (nhds 0) := by
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall fun n ↦ abs_nonneg _
    · exact Filter.Eventually.of_forall fun n ↦ by
        simpa only [defect, state] using
          hvisible (N + n + 1) (hindex n) _ (hmem n)
    · exact hboundTendsto
  have hdefect : Tendsto defect atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using hdefectAbs
  have hA (n : ℕ) :
      scalarHopfStateA
          (state n) =
        source.germ.recovery periodic.orbitParameter +
          periodicUnitCurveExtension
            (periodic.branch.picardProfile periodic.amplitude)
            (harmonicMeshTime N n / periodic.orbitTimeScale) 0 +
          scalarHopfStateA (error n) := by
    simp only [SpectralNonconstantCenteredPeriodicProfile.physicalOrbitProfile,
      SpectralNonconstantCenteredPeriodicProfile.physicalCenteredProfile,
      periodicUnitCurveExtensionAtPeriod, ScalarHopfLeadingGerm.equilibrium,
      scalarHopfStateA, state]
    rfl
  have hphasePointwise (n : ℕ) :
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot
            periodic.orbitParameter (scalarHopfStateA (state n)) i -
        periodic.phasePPhysicalWeightProfile i (harmonicMeshTime N n) =
        -(scalarHopfStateA (error n) *
            (source.Q periodic.orbitParameter).eval
              (source.germ.coreRoot periodic.orbitParameter i) /
            (scalarHopfDelta source.germ.coreRoot periodic.orbitParameter).derivative.eval
              (source.germ.coreRoot periodic.orbitParameter i)) := by
    rw [hA n]
    unfold SpectralNonconstantCenteredPeriodicProfile.phasePPhysicalWeightProfile
      SpectralNonconstantCenteredPeriodicProfile.phasePWeightProfile
    exact scalarHopfPhaseWeightP_add_sub source.Q source.germ.coreRoot
      periodic.orbitParameter
      (source.germ.recovery periodic.orbitParameter +
        periodicUnitCurveExtension
          (periodic.branch.picardProfile periodic.amplitude)
          (harmonicMeshTime N n / periodic.orbitTimeScale) 0)
      (scalarHopfStateA (error n)) i
  have hcoordinate :
      Tendsto (fun n ↦ scalarHopfStateA (error n)) atTop (nhds 0) := by
    simpa only [scalarHopfStateA, Pi.zero_apply] using
      (tendsto_pi_nhds.mp herror (0 : Fin (r + 3)))
  have hphase : Tendsto (fun n ↦
      scalarHopfPhaseWeightP source.Q source.germ.coreRoot
            periodic.orbitParameter (scalarHopfStateA (state n)) i -
        periodic.phasePPhysicalWeightProfile i (harmonicMeshTime N n))
      atTop (nhds 0) := by
    rw [show (fun n ↦
        scalarHopfPhaseWeightP source.Q source.germ.coreRoot
              periodic.orbitParameter (scalarHopfStateA (state n)) i -
          periodic.phasePPhysicalWeightProfile i (harmonicMeshTime N n)) =
        (fun n ↦ -(scalarHopfStateA (error n) *
        (source.Q periodic.orbitParameter).eval
          (source.germ.coreRoot periodic.orbitParameter i) /
        (scalarHopfDelta source.germ.coreRoot periodic.orbitParameter).derivative.eval
          (source.germ.coreRoot periodic.orbitParameter i))) by
      funext n
      exact hphasePointwise n]
    convert ((hcoordinate.mul_const
      ((source.Q periodic.orbitParameter).eval
        (source.germ.coreRoot periodic.orbitParameter i))).div_const
          ((scalarHopfDelta source.germ.coreRoot periodic.orbitParameter).derivative.eval
            (source.germ.coreRoot periodic.orbitParameter i))).neg using 1 <;> simp
  have hsum := hdefect.add hphase
  convert hsum using 1
  · funext n
    dsimp only [defect, state]
    ring
  · simp

end

end ProofProject
