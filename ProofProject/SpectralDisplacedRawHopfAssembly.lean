module

public import ProofProject.SpectralDisplacedRawThetaAnalyticity
public import ProofProject.SpectralGenericBlockExpectedCharacteristic

@[expose] public section


/-!
# The displaced successor has the selected visible Hopf germ

This is the noncircular Hopf assembly used by degree elevation. The
quadratic `U²` coefficients remain arbitrary analytic inputs: they affect the
nonlinear field but neither its critical Jacobian nor its characteristic
germ. The actual coefficients can therefore be plugged in afterwards.
-/

namespace ProofProject

noncomputable section

open Filter Matrix Polynomial

set_option maxHeartbeats 8000000

namespace SpectralDisplacedAnalyticFullRootGerm

/-- Reduced trace centered at the selected displaced parameter. -/
def centeredRawThetaTrace
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (mu : ℝ) : ℝ :=
  germ.rawCriticalThetaReducedTrace beta qTwo (point.parameter + mu)

/-- Quadratic constant centered at the selected displaced
parameter. -/
def centeredRawThetaConstant
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (mu : ℝ) : ℝ :=
  germ.rawCriticalThetaConstant beta qTwo (point.parameter + mu)

theorem rawLeadingData_kappa_ne_at_parameter
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    (germ.rawLeadingData beta qTwo).kappa point.parameter ≠ 0 := by
  have hcore : ∀ i, germ.coreRoot point.parameter i ≠
      germ.recovery point.parameter :=
    germ.core_eval_ne_eventually.self_of_nhds
  have hdelta : (scalarHopfDelta germ.coreRoot point.parameter).eval
      (germ.recovery point.parameter) ≠ 0 := by
    simp only [scalarHopfDelta, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (by
      intro i _
      simpa using sub_ne_zero.mpr (hcore i).symm)
  exact div_ne_zero (mul_ne_zero (by norm_num) hdelta)
    germ.elevatedC0_pos.ne'

theorem centeredRawThetaInvariants_analyticAt
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    AnalyticAt ℝ (germ.centeredRawThetaTrace beta qTwo) 0 ∧
      AnalyticAt ℝ (germ.centeredRawThetaConstant beta qTwo) 0 := by
  have hshift : AnalyticAt ℝ (fun mu : ℝ ↦ point.parameter + mu) 0 :=
    analyticAt_const.add analyticAt_id
  rcases germ.rawCriticalThetaInvariants_analyticAt beta qTwo with
    ⟨htrace, hconstant⟩
  constructor
  · change AnalyticAt ℝ
      (germ.rawCriticalThetaReducedTrace beta qTwo ∘
        fun mu : ℝ ↦ point.parameter + mu) 0
    exact htrace.comp_of_eq hshift (by simp)
  · change AnalyticAt ℝ
      (germ.rawCriticalThetaConstant beta qTwo ∘
        fun mu : ℝ ↦ point.parameter + mu) 0
    exact hconstant.comp_of_eq hshift (by simp)

/-- The selected negative discriminant and Hopf zero transport exactly from
the normalized positive-elevation construction to the successor. -/
theorem centeredRawTheta_base_spectral
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    scalarHopfThetaDiscriminant
        (germ.centeredRawThetaTrace beta qTwo 0)
        (germ.centeredRawThetaConstant beta qTwo 0) < 0 ∧
      scalarHopfFunctionalFromTheta
        (germ.centeredRawThetaTrace beta qTwo 0)
        (germ.centeredRawThetaConstant beta qTwo 0) = 0 := by
  have ht :=
    (germ.normalizedThetaReducedTrace_eventuallyEq_raw beta qTwo).self_of_nhds
  have hc :=
    (germ.normalizedThetaConstant_eventuallyEq_raw beta qTwo).self_of_nhds
  change spectralParametricCriticalThetaReducedTrace
      (spectralParametricNormalizedTangentJetCarrier source)
        ((point.parameter, point.epsilon), germ.criticalCurve point.parameter) =
      germ.rawCriticalThetaReducedTrace beta qTwo point.parameter at ht
  change spectralParametricCriticalThetaConstant
      (spectralParametricNormalizedTangentJetCarrier source)
        ((point.parameter, point.epsilon), germ.criticalCurve point.parameter) =
      germ.rawCriticalThetaConstant beta qTwo point.parameter at hc
  have hdisc := point.theta_discriminant_neg
  change spectralParametricCriticalThetaReducedTrace
      (spectralParametricNormalizedTangentJetCarrier source)
        ((point.parameter, point.epsilon), germ.criticalCurve point.parameter) ^ 2 -
      4 * spectralParametricCriticalThetaConstant
        (spectralParametricNormalizedTangentJetCarrier source)
        ((point.parameter, point.epsilon), germ.criticalCurve point.parameter) < 0
    at hdisc
  rw [ht, hc] at hdisc
  have hzero := point.hopf_zero
  change spectralParametricCriticalThetaReducedTrace
        (spectralParametricNormalizedTangentJetCarrier source)
          ((point.parameter, point.epsilon), germ.criticalCurve point.parameter) /
        2 -
      (spectralParametricCriticalThetaReducedTrace
            (spectralParametricNormalizedTangentJetCarrier source)
              ((point.parameter, point.epsilon), germ.criticalCurve point.parameter) ^ 2 -
          4 * spectralParametricCriticalThetaConstant
            (spectralParametricNormalizedTangentJetCarrier source)
              ((point.parameter, point.epsilon), germ.criticalCurve point.parameter)) /
        4 = 0 at hzero
  rw [ht, hc] at hzero
  constructor
  · simpa [centeredRawThetaTrace, centeredRawThetaConstant,
      scalarHopfThetaDiscriminant] using hdisc
  · simpa [centeredRawThetaTrace, centeredRawThetaConstant,
      scalarHopfFunctionalFromTheta, scalarHopfThetaDiscriminant]
      using hzero

/-- Centering at the displaced parameter preserves the nonzero Hopf crossing
speed, after the normalized-to-germ identification. -/
theorem centeredRawTheta_functional_deriv_ne_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    deriv (fun mu ↦ scalarHopfFunctionalFromTheta
      (germ.centeredRawThetaTrace beta qTwo mu)
      (germ.centeredRawThetaConstant beta qTwo mu)) 0 ≠ 0 := by
  let normalized : ℝ → ℝ := fun q ↦
    spectralParametricCriticalHopfFunctional
      (spectralParametricNormalizedTangentJetCarrier source)
      ((q, point.epsilon), germ.criticalCurve q)
  let raw : ℝ → ℝ := fun q ↦ scalarHopfFunctionalFromTheta
    (germ.rawCriticalThetaReducedTrace beta qTwo q)
    (germ.rawCriticalThetaConstant beta qTwo q)
  have heq : normalized =ᶠ[nhds point.parameter] raw := by
    simpa [normalized, raw] using
      germ.normalizedHopfFunctional_eventuallyEq_raw beta qTwo
  have hderiv : deriv normalized point.parameter =
      deriv raw point.parameter := heq.deriv_eq
  have hnormalized : deriv normalized point.parameter ≠ 0 := by
    simpa [normalized, criticalCurve] using point.hopf_parameter_deriv_ne_zero
  have hraw : deriv raw point.parameter ≠ 0 := by
    rwa [hderiv] at hnormalized
  change deriv (fun mu ↦ raw (point.parameter + mu)) 0 ≠ 0
  simpa only [deriv_comp_const_add, add_zero] using hraw

/-- The actual successor state derivative has the expected scalar Hopf
characteristic as a centered parameter germ. -/
theorem rawLeadingData_centered_characteristic_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : AnalyticAt ℝ qTwo
      (point.parameter, germ.recovery point.parameter)) :
    ∀ᶠ mu in nhds 0,
      ((germ.rawLeadingData beta qTwo).centeredStateDerivativeMatrix
        point.parameter mu).charpoly =
      scalarHopfExpectedCharpoly (r + 1)
        (germ.centeredRawThetaTrace beta qTwo mu)
        (germ.centeredRawThetaConstant beta qTwo mu) := by
  let data := germ.rawLeadingData beta qTwo
  have hfield := germ.leadingField_analyticAt beta qTwo hbeta hqTwo
  have hequilibrium := germ.leadingGerm_equilibrium_analyticAt beta qTwo
  have hfieldNear := data.stateMap_equilibrium_eventually_differentiable
    point.parameter (by simpa [data, rawLeadingData,
      SpectralRawLeadingData.stateMap] using hfield) (by
        simpa [data, rawLeadingData] using hequilibrium)
  have hqa : Tendsto (fun q ↦ (q, germ.recovery q))
      (nhds point.parameter)
      (nhds (point.parameter, germ.recovery point.parameter)) :=
    tendsto_id.prodMk_nhds germ.recovery_analyticAt.continuousAt
  have htangentNear : ∀ᶠ q in nhds point.parameter,
      ∀ g : Fin 2, ∀ j : Fin ((r + 1) - 1),
        DifferentiableAt ℝ (fun a ↦ germ.tangent q a g j)
          (germ.recovery q) := by
    rw [Filter.eventually_all]
    intro g
    rw [Filter.eventually_all]
    intro j
    have hnear := hqa.eventually
      (germ.tangent_analyticAt_joint g j).eventually_analyticAt
    filter_upwards [hnear] with q hnear
    have hinsert : AnalyticAt ℝ (fun a : ℝ ↦ (q, a))
        (germ.recovery q) := analyticAt_const.prod analyticAt_id
    change DifferentiableAt ℝ
      ((fun qa : ℝ × ℝ ↦ germ.tangent qa.1 qa.2 g j) ∘
        fun a : ℝ ↦ (q, a)) (germ.recovery q)
    exact (hnear.comp hinsert).differentiableAt
  have hblock := data.blockReindex_stateDerivative_eventuallyEq_blockJacobian
    point.parameter hfieldNear (by
      simpa [data, rawLeadingData,
        SpectralDisplacedAnalyticFullRootGerm.leadingGerm] using
          htangentNear)
  have hqchar : ∀ᶠ q in nhds point.parameter,
      (data.stateDerivativeMatrix q).charpoly =
        scalarHopfExpectedCharpoly (r + 1)
          (germ.rawCriticalThetaReducedTrace beta qTwo q)
          (germ.rawCriticalThetaConstant beta qTwo q) := by
    filter_upwards [hblock, germ.actual_balances_eventually] with q hblock hbalance
    have htheta := germ.rawCriticalThetaMatrix_charpoly_of_balances
      beta qTwo q hbalance.1 hbalance.2
    have hgeneric :=
      spectralGenericBlockJacobian_charpoly_eq_scalarHopfExpected
        (n := r + 1) (Nat.le_trans source.restart_ge_four (Nat.le_succ r))
        (data.kappa q) (data.pLinear q) (data.qLinear q)
        (data.weightedNormal q) (data.weightedTangent q)
        (data.ell q) (data.dLinear q)
        (germ.rawCriticalThetaReducedTrace beta qTwo q)
        (germ.rawCriticalThetaConstant beta qTwo q) (by
          simpa [rawCriticalThetaMatrix, data] using htheta)
    calc
      (data.stateDerivativeMatrix q).charpoly =
          (spectralBlockReindexMatrix
            (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
            (data.stateDerivativeMatrix q)).charpoly :=
        (spectralBlockReindexMatrix_charpoly
          (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
          (data.stateDerivativeMatrix q)).symm
      _ = (data.blockJacobian q).charpoly := congrArg Matrix.charpoly hblock
      _ = _ := by simpa [SpectralRawLeadingData.blockJacobian] using hgeneric
  have hshiftAnalytic : AnalyticAt ℝ
      (fun mu : ℝ ↦ point.parameter + mu) 0 :=
    analyticAt_const.add analyticAt_id
  have hshift : Tendsto (fun mu : ℝ ↦ point.parameter + mu)
      (nhds 0) (nhds point.parameter) := by
    have h := hshiftAnalytic.continuousAt
    change Tendsto (fun mu : ℝ ↦ point.parameter + mu)
      (nhds 0) (nhds (point.parameter + 0)) at h
    simpa only [add_zero] using h
  have hcentered := hshift.eventually hqchar
  simpa [data, SpectralRawLeadingData.centeredStateDerivativeMatrix,
    centeredRawThetaTrace, centeredRawThetaConstant] using hcentered

/-- A visible Hopf package together with the exact projection identities
needed to insert it into the successor configuration. -/
structure SpectralDisplacedRawHopfPackage
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) where
  family : AnalyticVisibleHopfFamilySeed ((r + 1) + 3)
  characteristic : SpectralHopfCharacteristicGerm (r + 1) family
  parameter_eq : family.parameter = point.parameter
  visible_eq : family.linearData.visibleIndex = 0
  field_eq : family.field =
    scalarHopfLeadingField source.restart_succ_ge_two germ.elevatedP
      germ.elevatedQ germ.elevatedC0 (germ.leadingGerm beta qTwo)
  equilibrium_eq : family.equilibrium =
    (germ.leadingGerm beta qTwo).equilibrium source.restart_succ_ge_two

/-- The displaced successor determines a analytic visible
Hopf package with characteristic germ. -/
def analyticVisibleHopfPackage
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : AnalyticAt ℝ qTwo
      (point.parameter, germ.recovery point.parameter)) :
    SpectralDisplacedRawHopfPackage germ beta qTwo := by
  let data := germ.rawLeadingData beta qTwo
  have hfield := germ.leadingField_analyticAt beta qTwo hbeta hqTwo
  have hequilibrium := germ.leadingGerm_equilibrium_analyticAt beta qTwo
  have htangent : ∀ g : Fin 2, ∀ j : Fin ((r + 1) - 1),
      DifferentiableAt ℝ (fun a ↦ germ.tangent point.parameter a g j)
        (germ.recovery point.parameter) := by
    intro g j
    have hinsert : AnalyticAt ℝ (fun a : ℝ ↦ (point.parameter, a))
        (germ.recovery point.parameter) := analyticAt_const.prod analyticAt_id
    change DifferentiableAt ℝ
      ((fun qa : ℝ × ℝ ↦ germ.tangent qa.1 qa.2 g j) ∘
        fun a : ℝ ↦ (point.parameter, a)) (germ.recovery point.parameter)
    exact ((germ.tangent_analyticAt_joint g j).comp hinsert).differentiableAt
  have hbalance := germ.actual_balances_eventually.self_of_nhds
  have huniversal := germ.rawCriticalThetaMatrix_mulVec_universal_of_balances
    beta qTwo point.parameter hbalance.1 hbalance.2
  rcases germ.centeredRawThetaInvariants_analyticAt beta qTwo with
    ⟨htrace, hconstant⟩
  rcases germ.centeredRawTheta_base_spectral beta qTwo with
    ⟨hdisc, hzero⟩
  let assembled := data.analyticVisibleHopfSeedAndCharacteristic
    (Nat.le_trans source.restart_ge_four (Nat.le_succ r)) point.parameter
    (by simpa [data, rawLeadingData,
      SpectralRawLeadingData.stateMap] using hfield)
    (by simpa [data, rawLeadingData] using hequilibrium)
    (by simpa [data, rawLeadingData,
      SpectralRawLeadingData.stateMap] using
        germ.leadingField_equilibrium_eventually beta qTwo)
    (by simpa [data, rawLeadingData,
      SpectralDisplacedAnalyticFullRootGerm.leadingGerm] using htangent)
    (germ.rawLeadingData_kappa_ne_at_parameter beta qTwo)
    (germ.centeredRawThetaTrace beta qTwo)
    (germ.centeredRawThetaConstant beta qTwo)
    (germ.rawLeadingData_centered_characteristic_eventually
      beta qTwo hbeta hqTwo)
    htrace hconstant hdisc hzero
    (by simpa [rawCriticalThetaMatrix, data] using huniversal)
    (germ.centeredRawTheta_functional_deriv_ne_zero beta qTwo)
  refine
    { family := assembled.1
      characteristic := assembled.2
      parameter_eq := ?_
      visible_eq := ?_
      field_eq := ?_
      equilibrium_eq := ?_ }
  · rfl
  · dsimp only [assembled]
    unfold SpectralRawLeadingData.analyticVisibleHopfSeedAndCharacteristic
    dsimp only
    unfold analyticVisibleHopfSeedAndCharacteristicOfReindexedGenericBlock
    dsimp only
    unfold visibleTransverseHopfLinearDataOfReindexedGenericBlock
    dsimp only
    unfold visibleTransverseHopfLinearDataOfExpectedCharpoly
    generalize hspec : scalarHopfFrequencyFromTheta_spec hdisc hzero = spec
    rcases spec with ⟨homega, htraceValue, hconstantValue⟩
    rfl
  · rfl
  · rfl

/-- Sigma-form retained for callers that only need the family and
characteristic. -/
def analyticVisibleHopfSeedAndCharacteristic
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : AnalyticAt ℝ qTwo
      (point.parameter, germ.recovery point.parameter)) :
    Σ seed : AnalyticVisibleHopfFamilySeed ((r + 1) + 3),
      SpectralHopfCharacteristicGerm (r + 1) seed :=
  let package := germ.analyticVisibleHopfPackage beta qTwo hbeta hqTwo
  ⟨package.family, package.characteristic⟩

end SpectralDisplacedAnalyticFullRootGerm

end

end ProofProject
