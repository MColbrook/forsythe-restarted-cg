module

public import ProofProject.TwoRestartCurrentIntrinsicEncoderAnalyticity
public import ProofProject.TwoRestartCurrentIntrinsicDecoderAnalyticity

@[expose] public section


/-!
# Analyticity of the physical return
-/

namespace ProofProject

noncomputable section

set_option maxHeartbeats 1200000 in
/-- The concrete current-chart, exact two-block physical joint return is
analytic at every regular retained source sheet. -/
theorem twoRestartCurrentIntrinsicPhysicalJointReturn_analyticAt_base
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    AnalyticAt ℝ
      (twoRestartCurrentIntrinsicPhysicalJointReturn
        configuration.source configuration.phase_coprime)
      (configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two
          configuration.source.parameter) := by
  let source := configuration.source
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let wP := twoRestartEmbeddedPhasePWeight source
  let p : TwoRestartParameterState r := (source.parameter, z₀)
  have hq : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦ qz.1) p := analyticAt_fst
  have hencoder : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦
        twoRestartCurrentIntrinsicChartToWeight source
          configuration.phase_coprime qz.1 qz.2) p := by
    simpa only [p, source, z₀] using
      twoRestartCurrentIntrinsicChartToWeight_joint_analyticAt_base
        source configuration.phase_coprime
  have hencoderBase :
      twoRestartCurrentIntrinsicChartToWeight source
          configuration.phase_coprime p.1 p.2 = wP := by
    simpa only [p, source, z₀, wP] using
      twoRestartCurrentIntrinsicChartToWeight_base
        source configuration.phase_coprime
  have hpairEncoder : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦
        (qz.1, twoRestartCurrentIntrinsicChartToWeight source
          configuration.phase_coprime qz.1 qz.2)) p :=
    hq.prod hencoder
  have hexact : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦
        spectralExactSquaredWeightReturn source qz.1
          (twoRestartCurrentIntrinsicChartToWeight source
            configuration.phase_coprime qz.1 qz.2)) p := by
    exact
      (twoRestartExactSquaredWeightReturn_joint_analyticAt_phaseP
        configuration).comp_of_eq hpairEncoder (by
          apply Prod.ext
          · rfl
          · exact hencoderBase)
  have hexactBase :
      spectralExactSquaredWeightReturn source p.1
          (twoRestartCurrentIntrinsicChartToWeight source
            configuration.phase_coprime p.1 p.2) = wP := by
    rw [hencoderBase]
    simpa only [p, source, wP] using
      twoRestartExactSquaredWeightReturn_phaseP configuration
  have hpairReturn : AnalyticAt ℝ
      (fun qz : TwoRestartParameterState r ↦
        (qz.1, spectralExactSquaredWeightReturn source qz.1
          (twoRestartCurrentIntrinsicChartToWeight source
            configuration.phase_coprime qz.1 qz.2))) p :=
    hq.prod hexact
  change AnalyticAt ℝ
    ((fun qw : ℝ × (Fin (r + 4) → ℝ) ↦
      twoRestartCurrentIntrinsicWeightToChart source qw.1 qw.2) ∘
      fun qz : TwoRestartParameterState r ↦
        (qz.1, spectralExactSquaredWeightReturn source qz.1
          (twoRestartCurrentIntrinsicChartToWeight source
            configuration.phase_coprime qz.1 qz.2))) p
  exact
    (twoRestartCurrentIntrinsicWeightToChart_joint_analyticAt_phaseP
      source).comp_of_eq hpairReturn (by
        apply Prod.ext
        · rfl
        · exact hexactBase)

/-- At the retained sheet, the physical return fixes the scalar
equilibrium exactly. -/
@[simp] theorem twoRestartCurrentIntrinsicPhysicalReturn_base
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    twoRestartCurrentIntrinsicPhysicalReturn configuration.source
        configuration.phase_coprime configuration.source.parameter
        (configuration.source.germ.equilibrium
          configuration.source.restart_ge_two
          configuration.source.parameter) =
      configuration.source.germ.equilibrium
        configuration.source.restart_ge_two
        configuration.source.parameter := by
  rw [twoRestartCurrentIntrinsicPhysicalReturn,
    twoRestartCurrentIntrinsicChartToWeight_base,
    twoRestartExactSquaredWeightReturn_phaseP,
    twoRestartCurrentIntrinsicWeightToChart_phaseP]

end

end ProofProject
