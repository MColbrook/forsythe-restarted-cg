module

public import ProofProject.SpectralElevatableHopfConfiguration
public import ProofProject.RestartFourCurrentQuadraticCoefficients

@[expose] public section


/-!
# The actual quadratic germ at restart four

The original restart-four carrier used the convenient
auxiliary choice `beta = qTwo = 0`. Those terms do not affect the critical
Jacobian, but two-restart expansion requires the coefficients belonging to the two-block return. This module replaces only those two fields by the
coefficients already extracted from the second pure-normal derivative of the
current intrinsic return.

No leading term is weakened: the Hopf family below is `scalarHopfLeadingField` for the repointed germ. The characteristic germ is
unchanged because the quadratic terms have zero first derivative on the
equilibrium face.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-! ## Repointing a scalar germ without changing its linear data -/

/-- Replace precisely the two pure-normal quadratic coefficient fields. -/
def ScalarHopfLeadingGerm.withQuadratic {r : ℕ}
    (germ : ScalarHopfLeadingGerm r)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin (r - 1) → ℝ) :
    ScalarHopfLeadingGerm r where
  coreRoot := germ.coreRoot
  externalRoot := germ.externalRoot
  recovery := germ.recovery
  amplitude := germ.amplitude
  tangent := germ.tangent
  beta := beta
  qTwo := qTwo

@[simp] theorem ScalarHopfLeadingGerm.withQuadratic_equilibrium
    {r : ℕ} (hr : 2 ≤ r) (germ : ScalarHopfLeadingGerm r)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin (r - 1) → ℝ) :
    (germ.withQuadratic beta qTwo).equilibrium hr = germ.equilibrium hr := by
  rfl

/-- A carrier can be repointed to quadratic
coefficients once a Hopf family for the resulting leading field and
its characteristic germ have been supplied. All scalar/root/tangent data
are retained definitionally. -/
def SpectralElevatableHopfConfiguration.withQuadratic
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin (r - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (source.parameter, source.germ.recovery source.parameter))
    (hqTwo : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo qa j)
      (source.parameter, source.germ.recovery source.parameter))
    (family : AnalyticVisibleHopfFamilySeed (r + 3))
    (hparameter : family.parameter = source.parameter)
    (hvisible : family.linearData.visibleIndex = 0)
    (hfield : family.field =
      scalarHopfLeadingField
        (Nat.le_trans (by omega : 2 ≤ 4) source.restart_ge_four)
        source.P source.Q source.C0
        (source.germ.withQuadratic beta qTwo))
    (hequilibrium : family.equilibrium =
      source.germ.equilibrium
        (Nat.le_trans (by omega : 2 ≤ 4) source.restart_ge_four))
    (characteristic : SpectralHopfCharacteristicGerm r family) :
    SpectralElevatableHopfConfiguration r where
  restart_ge_four := source.restart_ge_four
  parameter := source.parameter
  parameterDomain := source.parameterDomain
  recoveryDomain := source.recoveryDomain
  parameter_mem := source.parameter_mem
  parameterDomain_mem_nhds := source.parameterDomain_mem_nhds
  P := source.P
  Q := source.Q
  C0 := source.C0
  C0_pos := source.C0_pos
  removedRoot := source.removedRoot
  germ := source.germ.withQuadratic beta qTwo
  recovery_mem := source.recovery_mem
  recoveryDomain_mem_nhds := source.recoveryDomain_mem_nhds
  recovery_external_ne := source.recovery_external_ne
  P_recovery_ne := source.P_recovery_ne
  Q_recovery_ne := source.Q_recovery_ne
  amplitude_pos := source.amplitude_pos
  P_monic_on := source.P_monic_on
  Q_monic_on := source.Q_monic_on
  factorization_on := source.factorization_on
  external_sheet_on := source.external_sheet_on
  coreRoot_injective_on := source.coreRoot_injective_on
  removedRoot_injective_on := source.removedRoot_injective_on
  core_removed_ne_on := source.core_removed_ne_on
  externalRoot_injective_on := source.externalRoot_injective_on
  core_external_ne_on := source.core_external_ne_on
  externalRoot_simple_on := source.externalRoot_simple_on
  phaseP_pos := source.phaseP_pos
  phaseQ_pos := source.phaseQ_pos
  evalP_analyticAt := source.evalP_analyticAt
  evalQ_analyticAt := source.evalQ_analyticAt
  recovery_analyticAt := source.recovery_analyticAt
  coreRoot_analyticAt := source.coreRoot_analyticAt
  removedRoot_analyticAt := source.removedRoot_analyticAt
  externalRoot_analyticAt := source.externalRoot_analyticAt
  amplitude_analyticAt := source.amplitude_analyticAt
  tangent_analyticAt := source.tangent_analyticAt
  beta_analyticAt := hbeta
  qTwo_analyticAt := hqTwo
  tangentConstruction_on := source.tangentConstruction_on
  hopfFamily := family
  hopf_parameter := hparameter
  hopf_visible_recovery := hvisible
  hopf_field_eq := hfield
  hopf_equilibrium_eq := by
    simpa using hequilibrium
  hopfCharacteristic := characteristic

/-! ## Restart-four family and characteristic germ with arbitrary quadratic coefficients -/

/-- The centered derivative family is independent of the two quadratic
coefficients on a neighbourhood of the critical parameter. -/
theorem centeredRestartFourStateFDerivWithQuadratic_eventuallyEq_scalarJacobian
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)) :
    parameterizedStateFDeriv
        (centeredAnalyticHopfField
          (restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
            d hd beta qTwo hbeta hqTwo)) =ᶠ[nhds 0]
      (fun mu ↦
        ((restartFourScalarJacobian d (d.qStar + mu)).toLin'
          ).toContinuousLinearMap) := by
  let seed := restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
    d hd beta qTwo hbeta hqTwo
  have hglobal :=
    globalCenteredRestartFourStateFDerivWithQuadratic_eventuallyEq_scalarJacobian
      hd beta qTwo hbeta hqTwo
  have hsame := eventuallyEq_parameterizedStateFDeriv_of_eventuallyEq
    (globalCenteredAnalyticHopfField seed)
    (centeredAnalyticHopfField seed)
    (globalCenteredAnalyticHopfField_eventuallyEq seed)
  exact hsame.symm.trans hglobal

/-- The characteristic germ for any analytic choice of the
two actual quadratic coefficients. -/
def restartFourSpectralHopfCharacteristicGermWithQuadratic
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)) :
    SpectralHopfCharacteristicGerm 4
      (restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
        d hd beta qTwo hbeta hqTwo) := by
  let base := restartFourSpectralHopfCharacteristicGerm d hd
  refine
    { linearization := base.linearization
      thetaTrace := base.thetaTrace
      thetaConstant := base.thetaConstant
      linearization_zero := ?_
      stateDerivative_eventuallyEq := ?_
      thetaTrace_analyticAt := base.thetaTrace_analyticAt
      thetaConstant_analyticAt := base.thetaConstant_analyticAt
      characteristic_eventuallyEq := base.characteristic_eventuallyEq
      discriminant_neg := base.discriminant_neg
      functional_zero := base.functional_zero
      functional_deriv_ne_zero := base.functional_deriv_ne_zero }
  · calc
      base.linearization 0 =
          (restartFourAnalyticVisibleHopfFamilySeed d hd).linearData.linearization :=
        base.linearization_zero
      _ = (restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
            d hd beta qTwo hbeta hqTwo).linearData.linearization := rfl
  · exact
      ((centeredRestartFourStateFDerivWithQuadratic_eventuallyEq_scalarJacobian
          hd beta qTwo hbeta hqTwo).trans
        (centeredRestartFourStateFDeriv_eventuallyEq_scalarJacobian hd).symm).trans
          base.stateDerivative_eventuallyEq

/-! ## The restart-four quadratic germ -/

/-- The restart-four scalar germ whose pure-normal quadratic coefficients
are extracted from the same current intrinsic return. -/
def restartFourCurrentActualScalarHopfLeadingGerm
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ScalarHopfLeadingGerm 4 :=
  (restartFourScalarHopfLeadingGerm d).withQuadratic
    (restartFourCurrentActualBeta d hd)
    (restartFourCurrentActualQTwo d hd)

/-- The repointed scalar field is definitionally the complete restart-four
leading family with its actual quadratic coefficients. -/
theorem restartFour_currentActual_scalarHopfLeadingField
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    scalarHopfLeadingField (r := 4) (by omega)
        (fun _ ↦ restartFourP) restartFourQ restartFourC
        (restartFourCurrentActualScalarHopfLeadingGerm d hd) =
      restartFourLeadingFamilyWithQuadratic d
        (restartFourCurrentActualBeta d hd)
        (restartFourCurrentActualQTwo d hd) := by
  funext qz
  rw [scalarHopfLeadingField, scalarHopfStateJoin_four]
  funext i
  fin_cases i <;>
    simp [restartFourCurrentActualScalarHopfLeadingGerm,
      ScalarHopfLeadingGerm.withQuadratic,
      restartFourScalarHopfLeadingGerm,
      restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingField, restartFourKappa,
      scalarHopfStateA, scalarHopfStateU, scalarHopfStateB,
      scalarHopfStatePhi, scalarHopfStateB_four, scalarHopfStatePhi_four,
      Fin.sum_univ_two]

end

end ProofProject
