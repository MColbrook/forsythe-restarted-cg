module

public import ProofProject.SpectralDisplacedCarrierNeighborhood
public import ProofProject.SpectralDisplacedLeadingAnalyticity

@[expose] public section


/-!
# Assembly of a displaced scalar successor configuration

This module consumes the checked rectangular scalar/root/tangent carrier.
Only the actual quadratic germs and their actual Hopf family remain explicit
arguments; every field is filled from the displaced construction.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 1000000

theorem SpectralDisplacedCarrierNeighborhood.phaseP_pos
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    {germ : SpectralDisplacedAnalyticFullRootGerm source point}
    (carrier : SpectralDisplacedCarrierNeighborhood germ) :
    ∀ i, 0 < scalarHopfPhaseWeightP germ.elevatedQ germ.coreRoot
      point.parameter (germ.recovery point.parameter) i := by
  intro i
  let target := carrier.phaseSlice.target
  have hcoreLiteral := germ.coreRoot_eventuallyEq_literalFull.self_of_nhds
  have hcore : target.factor.coreRoot source.restart_succ_ge_two =
      germ.coreRoot point.parameter :=
    carrier.phaseSlice.core_eq.trans hcoreLiteral.symm
  have hdelta : target.factor.delta source.restart_succ_ge_two =
      scalarHopfDelta germ.coreRoot point.parameter := by
    change (∏ i : Fin ((r + 1) + 2),
      (X - C (target.factor.coreRoot source.restart_succ_ge_two i))) =
        ∏ i : Fin ((r + 1) + 2),
          (X - C (germ.coreRoot point.parameter i))
    rw [hcore]
  have h := target.phaseP_pos i
  simpa [target, ScalarEqualityFactorConfiguration.phaseWeightP,
    scalarHopfPhaseWeightP, carrier.phaseSlice.Q_eq,
    carrier.phaseSlice.recovery_eq, hcore, hdelta] using h

theorem SpectralDisplacedCarrierNeighborhood.phaseQ_pos
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    {germ : SpectralDisplacedAnalyticFullRootGerm source point}
    (carrier : SpectralDisplacedCarrierNeighborhood germ) :
    ∀ i, 0 < scalarHopfPhaseWeightQ germ.elevatedP germ.coreRoot
      point.parameter (germ.recovery point.parameter) i := by
  intro i
  let target := carrier.phaseSlice.target
  have hcoreLiteral := germ.coreRoot_eventuallyEq_literalFull.self_of_nhds
  have hcore : target.factor.coreRoot source.restart_succ_ge_two =
      germ.coreRoot point.parameter :=
    carrier.phaseSlice.core_eq.trans hcoreLiteral.symm
  have hdelta : target.factor.delta source.restart_succ_ge_two =
      scalarHopfDelta germ.coreRoot point.parameter := by
    change (∏ i : Fin ((r + 1) + 2),
      (X - C (target.factor.coreRoot source.restart_succ_ge_two i))) =
        ∏ i : Fin ((r + 1) + 2),
          (X - C (germ.coreRoot point.parameter i))
    rw [hcore]
  have h := target.phaseQ_pos i
  simpa [target, ScalarEqualityFactorConfiguration.phaseWeightQ,
    scalarHopfPhaseWeightQ, carrier.phaseSlice.P_eq,
    carrier.phaseSlice.recovery_eq, hcore, hdelta] using h

/-- Assemble the full successor after the actual quadratic
germs and their actual Hopf seed/characteristic have been constructed. -/
def SpectralDisplacedCarrierNeighborhood.toConfiguration
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    {germ : SpectralDisplacedAnalyticFullRootGerm source point}
    (carrier : SpectralDisplacedCarrierNeighborhood germ)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo qa j)
      (point.parameter, germ.recovery point.parameter))
    (family : AnalyticVisibleHopfFamilySeed ((r + 1) + 3))
    (hparameter : family.parameter = point.parameter)
    (hvisible : family.linearData.visibleIndex = 0)
    (hfield : family.field =
      scalarHopfLeadingField source.restart_succ_ge_two germ.elevatedP
        germ.elevatedQ germ.elevatedC0 (germ.leadingGerm beta qTwo))
    (hequilibrium : family.equilibrium =
      (germ.leadingGerm beta qTwo).equilibrium source.restart_succ_ge_two)
    (characteristic : SpectralHopfCharacteristicGerm (r + 1) family) :
    SpectralElevatableHopfConfiguration (r + 1) where
  restart_ge_four := Nat.le_trans source.restart_ge_four (Nat.le_succ r)
  parameter := point.parameter
  parameterDomain := carrier.parameter.parameterDomain
  recoveryDomain := carrier.tangent.recoveryDomain
  parameter_mem := carrier.parameter.parameter_mem
  parameterDomain_mem_nhds := carrier.parameter.parameterDomain_mem_nhds
  P := germ.elevatedP
  Q := germ.elevatedQ
  C0 := germ.elevatedC0
  C0_pos := germ.elevatedC0_pos
  removedRoot := germ.removedRoot
  germ := germ.leadingGerm beta qTwo
  recovery_mem := carrier.tangent.recovery_mem
  recoveryDomain_mem_nhds := carrier.tangent.recoveryDomain_mem_nhds
  recovery_external_ne := carrier.recovery_external_ne
  P_recovery_ne := carrier.P_recovery_ne
  Q_recovery_ne := carrier.Q_recovery_ne
  amplitude_pos := by
    intro g
    simpa [SpectralDisplacedAnalyticFullRootGerm.leadingGerm,
      SpectralDisplacedAnalyticFullRootGerm.amplitude] using
      point.amplitude_pos g
  P_monic_on := carrier.parameter.P_monic_on
  Q_monic_on := carrier.parameter.Q_monic_on
  factorization_on := carrier.parameter.factorization_on
  external_sheet_on := carrier.parameter.external_sheet_on
  coreRoot_injective_on := carrier.parameter.coreRoot_injective_on
  removedRoot_injective_on := carrier.parameter.removedRoot_injective_on
  core_removed_ne_on := carrier.parameter.core_removed_ne_on
  externalRoot_injective_on := carrier.parameter.externalRoot_injective_on
  core_external_ne_on := carrier.parameter.core_external_ne_on
  externalRoot_simple_on := carrier.parameter.externalRoot_simple_on
  phaseP_pos := carrier.phaseP_pos
  phaseQ_pos := carrier.phaseQ_pos
  evalP_analyticAt := by
    intro t
    change AnalyticAt ℝ
      (spectralElevatedEvalP source point.epsilon⁻¹)
      (point.parameter, t)
    exact point.elevatedEvalP_analyticAt t
  evalQ_analyticAt := by
    intro t
    change AnalyticAt ℝ
      (spectralElevatedEvalQ source point.epsilon⁻¹)
      (point.parameter, t)
    exact point.elevatedEvalQ_analyticAt t
  recovery_analyticAt := germ.recovery_analyticAt
  coreRoot_analyticAt := germ.coreRoot_analyticAt
  removedRoot_analyticAt := germ.removedRoot_analyticAt
  externalRoot_analyticAt := by
    intro g
    let proj : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    change AnalyticAt ℝ (proj ∘ germ.externalRoot) point.parameter
    exact (proj.analyticAt _).comp germ.externalRoot_analyticAt
  amplitude_analyticAt := germ.amplitude_analyticAt
  tangent_analyticAt := germ.tangent_analyticAt_joint
  beta_analyticAt := hbeta
  qTwo_analyticAt := hqTwo
  tangentConstruction_on := carrier.tangent.tangentConstruction_on
  hopfFamily := family
  hopf_parameter := hparameter
  hopf_visible_recovery := hvisible
  hopf_field_eq := hfield
  hopf_equilibrium_eq := hequilibrium
  hopfCharacteristic := characteristic

/-- The assembled successor is definitionally the one-step
polynomial elevation at inverse distance `epsilon⁻¹`. -/
def SpectralDisplacedCarrierNeighborhood.toOneStep
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    {germ : SpectralDisplacedAnalyticFullRootGerm source point}
    (_carrier : SpectralDisplacedCarrierNeighborhood germ)
    (target : SpectralElevatableHopfConfiguration (r + 1))
    (hP : target.P = germ.elevatedP)
    (hQ : target.Q = germ.elevatedQ)
    (hC0 : target.C0 = germ.elevatedC0) :
    SpectralElevatableHopfOneStep source where
  target := target
  distance := point.epsilon⁻¹
  distance_pos := inv_pos.mpr point.epsilon_pos
  P_eventuallyEq := by
    filter_upwards [] with q
    rw [hP]
    rfl
  Q_eventuallyEq := by
    filter_upwards [] with q
    rw [hQ]
    rfl
  C0_eq := by
    rw [hC0]
    rfl

end

end ProofProject
