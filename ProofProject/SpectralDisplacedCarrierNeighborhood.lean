module

public import ProofProject.SpectralDisplacedExternalSimple

@[expose] public section


/-!
# A rectangular actual-successor carrier neighborhood

The configuration interface requires one parameter
neighborhood and one recovery neighborhood on whose Cartesian product every
tangent column is literal. This file extracts that rectangle from the
joint displaced germ and retains all scalar/root conditions needed by the
successor carrier.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

set_option maxHeartbeats 500000

/-- Scalar and root laws retained on one parameter neighborhood. -/
structure SpectralDisplacedParameterNeighborhood
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) where
  parameterDomain : Set ℝ
  parameter_mem : point.parameter ∈ parameterDomain
  parameterDomain_mem_nhds : parameterDomain ∈ nhds point.parameter
  P_monic_on : ∀ q ∈ parameterDomain,
    IsMonicOfDegree (germ.elevatedP q) (r + 1)
  Q_monic_on : ∀ q ∈ parameterDomain,
    IsMonicOfDegree (germ.elevatedQ q) (r + 1)
  factorization_on : ∀ q ∈ parameterDomain,
    germ.elevatedP q * germ.elevatedQ q - C germ.elevatedC0 =
      germ.delta q * germ.H q
  coreRoot_injective_on : ∀ q ∈ parameterDomain,
    Function.Injective (germ.coreRoot q)
  removedRoot_injective_on : ∀ q ∈ parameterDomain,
    Function.Injective (germ.removedRoot q)
  core_removed_ne_on : ∀ q ∈ parameterDomain, ∀ i j,
    germ.coreRoot q i ≠ germ.removedRoot q j
  external_sheet_on : ∀ q ∈ parameterDomain, ∀ g,
    (germ.elevatedP q).eval (germ.externalRoot q g) *
      (germ.elevatedQ q).eval (germ.externalRoot q g) = -germ.elevatedC0
  externalRoot_injective_on : ∀ q ∈ parameterDomain,
    Function.Injective (germ.externalRoot q)
  core_external_ne_on : ∀ q ∈ parameterDomain, ∀ i g,
    germ.coreRoot q i ≠ germ.externalRoot q g
  externalRoot_simple_on : ∀ q ∈ parameterDomain, ∀ g,
    deriv (fun t ↦
      (germ.elevatedP q).eval t * (germ.elevatedQ q).eval t)
      (germ.externalRoot q g) ≠ 0

/-- The tangent construction on one Cartesian neighborhood. -/
structure SpectralDisplacedTangentNeighborhood
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (parameterDomain : Set ℝ) where
  recoveryDomain : Set ℝ
  recovery_mem : germ.recovery point.parameter ∈ recoveryDomain
  recoveryDomain_mem_nhds : recoveryDomain ∈
    nhds (germ.recovery point.parameter)
  tangentConstruction_on : ∀ q ∈ parameterDomain,
    ∀ a ∈ recoveryDomain, ∀ g,
      IsScalarHopfTangentConstruction source.restart_succ_ge_two
        (germ.elevatedP q) (germ.elevatedQ q) germ.elevatedC0
        (germ.delta q) a (germ.externalRoot q g)
        (scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
          germ.externalRoot q a g)
        (germ.tangent q a g)

/-- All non-data needed to build the actual successor carrier, split
into small dependent records so kernel elaboration remains predictable. -/
structure SpectralDisplacedCarrierNeighborhood
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) where
  phaseSlice : SpectralDisplacedPositivePhaseSlice germ point.parameter
  parameter : SpectralDisplacedParameterNeighborhood germ
  tangent : SpectralDisplacedTangentNeighborhood germ
    parameter.parameterDomain
  P_recovery_ne : (germ.elevatedP point.parameter).eval
    (germ.recovery point.parameter) ≠ 0
  Q_recovery_ne : (germ.elevatedQ point.parameter).eval
    (germ.recovery point.parameter) ≠ 0
  recovery_external_ne : ∀ g,
    germ.externalRoot point.parameter g ≠ germ.recovery point.parameter

/-- Joint local persistence supplies an product neighborhood rather
than only a condition along the critical graph. -/
theorem SpectralDisplacedAnalyticFullRootGerm.exists_carrierNeighborhood
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    Nonempty (@SpectralDisplacedCarrierNeighborhood r source point germ) := by
  let tangentSet : Set (ℝ × ℝ) := {qa | ∀ g,
    IsScalarHopfTangentConstruction source.restart_succ_ge_two
      (germ.elevatedP qa.1) (germ.elevatedQ qa.1) germ.elevatedC0
      (germ.delta qa.1) qa.2 (germ.externalRoot qa.1 g)
      (scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
        germ.externalRoot qa.1 qa.2 g)
      (germ.tangent qa.1 qa.2 g)}
  have htangent : tangentSet ∈
      nhds (point.parameter, germ.recovery point.parameter) :=
    germ.tangentConstruction_eventually_joint
  obtain ⟨UT, hUT, VT, hVT, hT⟩ := mem_nhds_prod_iff.mp htangent
  let pMonicSet : Set ℝ :=
    {q | IsMonicOfDegree (germ.elevatedP q) (r + 1)}
  let qMonicSet : Set ℝ :=
    {q | IsMonicOfDegree (germ.elevatedQ q) (r + 1)}
  let factorizationSet : Set ℝ := {q |
    germ.elevatedP q * germ.elevatedQ q - C germ.elevatedC0 =
      germ.delta q * germ.H q}
  let coreInjectiveSet : Set ℝ :=
    {q | Function.Injective (germ.coreRoot q)}
  let removedInjectiveSet : Set ℝ :=
    {q | Function.Injective (germ.removedRoot q)}
  let crossSet : Set ℝ :=
    {q | ∀ i j, germ.coreRoot q i ≠ germ.removedRoot q j}
  let externalSheetSet : Set ℝ := {q | ∀ g,
    (germ.elevatedP q).eval (germ.externalRoot q g) *
      (germ.elevatedQ q).eval (germ.externalRoot q g) = -germ.elevatedC0}
  let externalInjectiveSet : Set ℝ :=
    {q | Function.Injective (germ.externalRoot q)}
  let coreExternalSet : Set ℝ :=
    {q | ∀ i g, germ.coreRoot q i ≠ germ.externalRoot q g}
  let externalSimpleSet : Set ℝ := {q | ∀ g,
    deriv (fun t ↦
      (germ.elevatedP q).eval t * (germ.elevatedQ q).eval t)
      (germ.externalRoot q g) ≠ 0}
  have hpMonic : pMonicSet ∈ nhds point.parameter :=
    germ.elevatedP_monic_eventually
  have hqMonic : qMonicSet ∈ nhds point.parameter :=
    germ.elevatedQ_monic_eventually
  have hfactorization : factorizationSet ∈ nhds point.parameter :=
    germ.factorization_eventually
  have hcoreInjective : coreInjectiveSet ∈ nhds point.parameter :=
    germ.coreRoot_injective_eventually
  have hremovedInjective : removedInjectiveSet ∈ nhds point.parameter :=
    germ.removedRoot_injective_eventually
  have hcross : crossSet ∈ nhds point.parameter :=
    germ.core_removed_ne_eventually
  have hexternalSheet : externalSheetSet ∈ nhds point.parameter :=
    germ.external_sheet_eventually
  have hexternalInjective : externalInjectiveSet ∈ nhds point.parameter :=
    germ.externalRoot_injective_eventually
  have hcoreExternal : coreExternalSet ∈ nhds point.parameter := by
    filter_upwards [germ.equality_external_ne_eventually] with q hq
    intro i g
    exact hq _ g
  have hexternalSimple : externalSimpleSet ∈ nhds point.parameter :=
    germ.externalRoot_simple_eventually
  let algebraicSet := pMonicSet ∩
    (qMonicSet ∩ (factorizationSet ∩
      (coreInjectiveSet ∩ removedInjectiveSet)))
  let sheetSet := crossSet ∩
    (externalSheetSet ∩ (externalInjectiveSet ∩
      (coreExternalSet ∩ externalSimpleSet)))
  have halgebraic : algebraicSet ∈ nhds point.parameter :=
    inter_mem hpMonic (inter_mem hqMonic (inter_mem hfactorization
      (inter_mem hcoreInjective hremovedInjective)))
  have hsheet : sheetSet ∈ nhds point.parameter :=
    inter_mem hcross (inter_mem hexternalSheet (inter_mem hexternalInjective
      (inter_mem hcoreExternal hexternalSimple)))
  let parameterDomain := UT ∩ (algebraicSet ∩ sheetSet)
  have hparameterDomain : parameterDomain ∈ nhds point.parameter :=
    inter_mem hUT (inter_mem halgebraic hsheet)
  have hpointParameter : point.parameter ∈ parameterDomain :=
    mem_of_mem_nhds hparameterDomain
  have hpointRecovery : germ.recovery point.parameter ∈ VT :=
    mem_of_mem_nhds hVT
  let phaseSlice := Classical.choice
    germ.exists_positivePhaseSlice_eventually.self_of_nhds
  have hPOn : ∀ q ∈ parameterDomain,
      IsMonicOfDegree (germ.elevatedP q) (r + 1) := by
    intro q hq
    exact hq.2.1.1
  have hQOn : ∀ q ∈ parameterDomain,
      IsMonicOfDegree (germ.elevatedQ q) (r + 1) := by
    intro q hq
    exact hq.2.1.2.1
  have hfactorOn : ∀ q ∈ parameterDomain,
      germ.elevatedP q * germ.elevatedQ q - C germ.elevatedC0 =
        germ.delta q * germ.H q := by
    intro q hq
    exact hq.2.1.2.2.1
  have hcoreInjectiveOn : ∀ q ∈ parameterDomain,
      Function.Injective (germ.coreRoot q) := by
    intro q hq
    exact hq.2.1.2.2.2.1
  have hremovedInjectiveOn : ∀ q ∈ parameterDomain,
      Function.Injective (germ.removedRoot q) := by
    intro q hq
    exact hq.2.1.2.2.2.2
  have hcrossOn : ∀ q ∈ parameterDomain, ∀ i j,
      germ.coreRoot q i ≠ germ.removedRoot q j := by
    intro q hq
    exact hq.2.2.1
  have hexternalSheetOn : ∀ q ∈ parameterDomain, ∀ g,
      (germ.elevatedP q).eval (germ.externalRoot q g) *
        (germ.elevatedQ q).eval (germ.externalRoot q g) =
          -germ.elevatedC0 := by
    intro q hq
    exact hq.2.2.2.1
  have hexternalInjectiveOn : ∀ q ∈ parameterDomain,
      Function.Injective (germ.externalRoot q) := by
    intro q hq
    exact hq.2.2.2.2.1
  have hcoreExternalOn : ∀ q ∈ parameterDomain, ∀ i g,
      germ.coreRoot q i ≠ germ.externalRoot q g := by
    intro q hq
    exact hq.2.2.2.2.2.1
  have hexternalSimpleOn : ∀ q ∈ parameterDomain, ∀ g,
      deriv (fun t ↦
        (germ.elevatedP q).eval t * (germ.elevatedQ q).eval t)
        (germ.externalRoot q g) ≠ 0 := by
    intro q hq
    exact hq.2.2.2.2.2.2
  have htangentOn : ∀ q ∈ parameterDomain, ∀ a ∈ VT, ∀ g,
      IsScalarHopfTangentConstruction source.restart_succ_ge_two
        (germ.elevatedP q) (germ.elevatedQ q) germ.elevatedC0
        (germ.delta q) a (germ.externalRoot q g)
        (scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
          germ.externalRoot q a g)
        (germ.tangent q a g) := by
    intro q hq a ha
    change (q, a) ∈ tangentSet
    exact hT ⟨hq.1, ha⟩
  let parameterData :=
    @SpectralDisplacedParameterNeighborhood.mk r source point germ
      parameterDomain hpointParameter hparameterDomain
      hPOn hQOn hfactorOn hcoreInjectiveOn hremovedInjectiveOn hcrossOn
      hexternalSheetOn hexternalInjectiveOn hcoreExternalOn hexternalSimpleOn
  let tangentData :=
    @SpectralDisplacedTangentNeighborhood.mk r source point germ
      parameterDomain VT hpointRecovery hVT htangentOn
  have hPRecovery : (germ.elevatedP point.parameter).eval
      (germ.recovery point.parameter) ≠ 0 := by
    simpa [SpectralDisplacedAnalyticFullRootGerm.elevatedP,
      SpectralDisplacedAnalyticFullRootGerm.recovery] using
      point.elevated_P_recovery_ne
  have hQRecovery : (germ.elevatedQ point.parameter).eval
      (germ.recovery point.parameter) ≠ 0 := by
    simpa [SpectralDisplacedAnalyticFullRootGerm.elevatedQ,
      SpectralDisplacedAnalyticFullRootGerm.recovery] using
      point.elevated_Q_recovery_ne
  exact ⟨@SpectralDisplacedCarrierNeighborhood.mk r source point germ
    phaseSlice parameterData tangentData hPRecovery hQRecovery
    germ.external_recovery_ne_at_parameter⟩

end

end ProofProject
