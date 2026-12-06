module

public import RestartedCG.HopfPeriodicOrbitStatement
public import ProofProject.SpectralPeriodicLiteralLeadingDynamics
public import ProofProject.SpectralDisplacedShadowRealization
public import ProofProject.SpectralNormalizedCriticalMap

@[expose] public section


namespace RestartedCG

open ProofProject Filter Set
open scoped Topology BigOperators

theorem hopfPeriodicOrbit : hopfPeriodicOrbitStatement := by
  intro s configuration ε hε
  dsimp only
  let source := configuration.source
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let center := (source.parameter, z₀)
  let mass : ℝ × (Fin (s + 3) → ℝ) → (Fin 2 → ℝ) := fun p ↦ hopfPeriodicMass source p.1 p.2
  have hmass : ContinuousAt mass center := by
    apply continuousAt_pi.mpr
    intro g
    have hA : ContinuousAt (fun q : ℝ ↦ source.germ.amplitude q g) source.parameter :=
      (source.amplitude_analyticAt g).continuousAt
    have hfst : ContinuousAt (Prod.fst : ℝ × (Fin (s + 3) → ℝ) → ℝ) center := continuousAt_fst
    have h₁ : ContinuousAt (fun p : ℝ × (Fin (s + 3) → ℝ) ↦ source.germ.amplitude p.1 g) center :=
      Filter.Tendsto.comp hA hfst
    have h₂ : ContinuousAt (fun p : ℝ × (Fin (s + 3) → ℝ) ↦ scalarHopfStatePhi p.2 g) center := by
      apply (continuous_apply _).continuousAt.comp continuousAt_snd
    have hexp := Real.continuous_exp.continuousAt.comp h₂
    exact h₁.mul hexp
  have hmass₀ : mass center = source.germ.amplitude source.parameter := by
    funext g
    simp [mass, center, z₀, hopfPeriodicMass, ScalarHopfLeadingGerm.equilibrium]
  have hmassNear : mass ⁻¹' Metric.ball (source.germ.amplitude source.parameter) ε ∈ nhds center := by
    apply hmass.tendsto
    rw [hmass₀]
    exact Metric.ball_mem_nhds _ hε
  obtain ⟨R, _, hR, _, hanalytic, _⟩ := source.exists_leading_uniformTaylorTube
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    (inter_mem (Metric.closedBall_mem_nhds center hR) hmassNear)
  have hamp : {q | ∀ g, 0 < source.germ.amplitude q g} ∈ nhds source.parameter := by
    apply eventually_all.mpr
    intro g
    exact (source.amplitude_analyticAt g).continuousAt.tendsto.eventually
      (Ioi_mem_nhds (source.amplitude_pos g))
  obtain ⟨γ, hq, hT, hZ⟩ := source.exists_nonconstantCenteredPeriodicProfile_in_tube
    (inter_mem configuration.regularParameterSet_mem_nhds
      (inter_mem (Metric.ball_mem_nhds _ hε) (inter_mem hamp hU)))
    (inter_mem (Metric.ball_mem_nhds _ hε) hV)
  let q := γ.orbitParameter
  let T := γ.orbitTimeScale
  let z := γ.physicalOrbitProfile
  let e := fun g t ↦ hopfPeriodicMass source q (z t) g
  have hqt : q ∈ configuration.regularParameterSet ∩
      (Metric.ball source.parameter ε ∩ ({q | ∀ g, 0 < source.germ.amplitude q g} ∩ U)) := hq
  have hZt (t : ℝ) : z t ∈ Metric.ball z₀ ε ∩ V := by
    simpa only [z, z₀, T, SpectralNonconstantCenteredPeriodicProfile.physicalOrbitProfile,
      SpectralNonconstantCenteredPeriodicProfile.physicalCenteredProfile,
      SpectralNonconstantCenteredPeriodicProfile.orbitParameter,
      SpectralNonconstantCenteredPeriodicProfile.orbitTimeScale,
      periodicUnitCurveExtensionAtPeriod] using hZ (t / T)
  have hjoint (t : ℝ) := hUV (show (q, z t) ∈ U ×ˢ V from ⟨hqt.2.2.2, (hZt t).2⟩)
  have hper : Function.Periodic z T := γ.physicalOrbitProfile_periodic
  have hder (t : ℝ) : HasDerivAt z (spectralLeadingJoint source (q, z t)) t :=
    γ.hasDerivAt_literalLeading hT (fun t ↦ hanalytic _ (hjoint t).1) t
  have hvisible : scalarHopfStateA (z 0) ≠ scalarHopfStateA (z (T / 2)) := by
    let i : Fin (s + 2) := 0
    have hphase (t : ℝ) : γ.phasePPhysicalWeightProfile i t =
        scalarHopfPhaseWeightP source.Q source.germ.coreRoot q (scalarHopfStateA (z t)) i := by
      have hproj : (source.germ.equilibrium source.restart_ge_two γ.orbitParameter) 0 =
          source.germ.recovery γ.orbitParameter :=
        scalarHopfStateA_stateJoin _ _ _ _ _
      simp only [SpectralNonconstantCenteredPeriodicProfile.phasePPhysicalWeightProfile,
        SpectralNonconstantCenteredPeriodicProfile.phasePWeightProfile, z,
        SpectralNonconstantCenteredPeriodicProfile.physicalOrbitProfile,
        SpectralNonconstantCenteredPeriodicProfile.physicalCenteredProfile,
        periodicUnitCurveExtensionAtPeriod, scalarHopfStateA, Pi.add_apply, q, hproj]
    intro heq
    apply γ.phasePPhysicalWeightProfile_distinct hT i
    rw [hphase, hphase, heq]
  refine ⟨q, T, z, hqt.1, hqt.2.1, hT, hper, ?_, hvisible, ?_, ?_, ?_⟩
  · intro g t
    change hopfPeriodicMass source q (z (t + T)) g = hopfPeriodicMass source q (z t) g
    rw [hper t]
  · intro t
    exact ⟨(hZt t).1, (hjoint t).2⟩
  · intro g t
    exact mul_pos (hqt.2.2.1 g) (Real.exp_pos _)
  · intro t
    have hκ := (hasDerivAt_pi.1 (hder t)) 0
    have hu := (hasDerivAt_pi.1 (hder t)) 1
    change HasDerivAt (fun p ↦ scalarHopfStateA (z p))
      (scalarHopfStateA (spectralLeadingJoint source (q, z t))) t at hκ
    change HasDerivAt (fun p ↦ scalarHopfStateU (z p))
      (scalarHopfStateU (spectralLeadingJoint source (q, z t))) t at hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [spectralLeadingJoint, scalarHopfLeadingField, scalarHopfStateA_stateJoin] using hκ
    · simpa only [spectralLeadingJoint, scalarHopfLeadingField, scalarHopfStateU_stateJoin,
        hopfPeriodicMass, mul_comm] using hu
    · intro j
      have hB := (hasDerivAt_pi.1 (hder t)) ⟨j + 2, by omega⟩
      change HasDerivAt (fun p ↦ scalarHopfStateB (z p) j)
        (scalarHopfStateB (spectralLeadingJoint source (q, z t)) j) t at hB
      simpa only [spectralLeadingJoint, scalarHopfLeadingField, scalarHopfStateB_stateJoin,
        hopfPeriodicMass, mul_comm] using hB
    · intro h
      have hlog := (hasDerivAt_pi.1 (hder t)) ⟨s + 1 + h, by omega⟩
      change HasDerivAt (fun p ↦ scalarHopfStatePhi (z p) h)
        (scalarHopfStatePhi (spectralLeadingJoint source (q, z t)) h) t at hlog
      simp only [spectralLeadingJoint, scalarHopfLeadingField, scalarHopfStatePhi_stateJoin] at hlog
      simpa only [source, hopfPeriodicMass, Function.comp_def, ← mul_assoc] using
        ((Real.hasDerivAt_exp (scalarHopfStatePhi (z t) h)).comp t hlog).const_mul
          (source.germ.amplitude q h)

end RestartedCG

#print axioms RestartedCG.hopfPeriodicOrbit
