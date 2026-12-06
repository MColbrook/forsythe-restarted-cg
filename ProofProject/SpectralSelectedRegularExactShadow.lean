module

public import ProofProject.SpectralRegularPeriodicLeadingDynamics
public import ProofProject.SpectralRegularExactShadow
public import ProofProject.LogTimeWeightShadowAssembly
public import ProofProject.TwoRestartRegularAllRestartAssembly

@[expose] public section


/-!
# Shadowing the selected regular periodic orbit

The chart determines the parameter neighbourhood. A periodic orbit inside
this neighbourhood then determines a tube and the admissible shadowing error.
-/

namespace ProofProject

noncomputable section

open Filter Set

local notation "SourceState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))

/-- The source-local, parameter-uniform conclusion with the quantifiers
needed by selection. -/
def TwoRestartRegularHopfConfiguration.HasUniformLocalCompatibility
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) : Prop :=
  ∃ parameterTube : Set ℝ,
    parameterTube ∈ nhds configuration.source.parameter ∧
    ∃ stateTube : Set (SourceState r),
      stateTube ∈ nhds
          (configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter) ∧
      ∀ (periodic : SpectralNonconstantCenteredPeriodicProfile
          configuration.source),
        periodic.orbitParameter ∈ parameterTube →
        (∀ t : ℝ, periodic.physicalOrbitProfile t ∈ stateTube) →
        Nonempty (TwoRestartLocalRescalingCompatibility periodic)

/-- A parameter-uniform local chart and localized selection supply the joint compatible selector consumed by generic. -/
theorem TwoRestartRegularHopfConfiguration.exists_compatibleSelector
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (hcompat : configuration.HasUniformLocalCompatibility) :
    ∀ (orbitRadius epsilon : ℝ),
      0 < orbitRadius → 0 < epsilon →
      ∃ periodic : SpectralNonconstantCenteredPeriodicProfile
          configuration.source,
        periodic.orbitParameter ∈ configuration.regularParameterSet ∧
        0 < periodic.orbitTimeScale ∧
        (∀ t : ℝ,
          (periodic.orbitParameter, periodic.physicalOrbitProfile t) ∈
              Metric.closedBall
                (configuration.source.parameter,
                  configuration.source.germ.equilibrium
                    configuration.source.restart_ge_two
                    configuration.source.parameter) orbitRadius ∧
          ‖parametricStateFDeriv
                (spectralLeadingJoint configuration.source)
                periodic.orbitParameter (periodic.physicalOrbitProfile t) -
              spectralCriticalJacobianCLM configuration.source‖ <
            epsilon) ∧
        Nonempty (TwoRestartLocalRescalingCompatibility periodic) := by
  intro orbitRadius epsilon horbitRadius hepsilon
  rcases hcompat with
    ⟨parameterTube, hparameterTube, stateTube, hstateTube, hlocal⟩
  obtain ⟨analyticRadius, C, hanalyticRadius, hC, _hanalytic, hderiv⟩ :=
    configuration.source.exists_leading_uniformTaylorTube
  let rho := min orbitRadius analyticRadius
  have hrho : 0 < rho := lt_min horbitRadius hanalyticRadius
  have hrhoAnalytic : rho ≤ analyticRadius := min_le_right _ _
  obtain ⟨periodic, hregular, hparameter, htime, horbit⟩ :=
    configuration.exists_periodicProfile_with_smallDerivative_in_tubes
      hparameterTube hstateTube hrho hC hepsilon (by
        intro p hp q hq
        exact hderiv p
          (Metric.closedBall_subset_closedBall hrhoAnalytic hp) q
          (Metric.closedBall_subset_closedBall hrhoAnalytic hq))
  refine ⟨periodic, hregular, htime, ?_, hlocal periodic hparameter ?_⟩
  · intro t
    refine ⟨Metric.closedBall_subset_closedBall (min_le_left _ _)
      (horbit t).2.1, (horbit t).2.2⟩
  · exact fun t ↦ (horbit t).1

/-- The local theorem implies an exact displaced-spectrum shadow for the selected regular periodic branch. -/
theorem TwoRestartRegularHopfConfiguration.exists_postHopfExactWeightShadow
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (hcompat : configuration.HasUniformLocalCompatibility) :
    ∃ periodic : SpectralNonconstantCenteredPeriodicProfile
        configuration.source,
      periodic.orbitParameter ∈ configuration.regularParameterSet ∧
      0 < periodic.orbitTimeScale ∧
      Nonempty (SpectralPostHopfExactWeightShadow periodic) := by
  obtain ⟨periodic, hregular, htime, compat, hshadow⟩ :=
    configuration.exists_exactCoordinateShadow_of_compatibleSelector
      (configuration.exists_compatibleSelector hcompat)
  rcases hshadow with ⟨shadow⟩
  exact ⟨periodic, hregular, htime,
    ⟨shadow.toPostHopfExactWeightShadow htime⟩⟩

/-- Uniform local compatibility gives an exact orbit whose weights shadow the selected regular orbit. -/
theorem twoRestartRegularSelectedPostHopfExactWeightShadow
    (hcompat : ∀ r : ℕ, 4 ≤ r →
      (configuration : TwoRestartRegularHopfConfiguration r) →
        configuration.HasUniformLocalCompatibility) :
    TwoRestartRegularSelectedPostHopfExactWeightShadowTheorem := by
  intro r hr configuration
  obtain ⟨periodic, _hregular, htime, hshadow⟩ :=
    configuration.exists_postHopfExactWeightShadow
      (hcompat r hr configuration)
  exact ⟨periodic, htime, hshadow⟩

end

end ProofProject
