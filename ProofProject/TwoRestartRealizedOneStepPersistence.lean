module

public import ProofProject.SpectralDisplacedSuccessorConfiguration
public import ProofProject.TwoRestartRegularOneStepPackaging
public import ProofProject.TwoRestartConcretePhysicalReturnAnalyticity

@[expose] public section


/-!
# Unconditional realized one-step persistence

The internal provisional successor is used only to name the current
return. The final successor is rebuilt with the pure-normal quadratic
coefficients extracted from that exact return; no arbitrary quadratic germ
is retained in the realized target.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 200000


/-- The current physical return depends only on the spectral and
coordinate data, not on the stored quadratic germs or their Hopf package. -/
private theorem twoRestartPhysicalJointReturn_congr_data
    {r : ℕ} (source₁ source₂ : SpectralElevatableHopfConfiguration r)
    (hparameter : source₁.parameter = source₂.parameter)
    (hP : source₁.P = source₂.P)
    (hQ : source₁.Q = source₂.Q)
    (hC0 : source₁.C0 = source₂.C0)
    (hremoved : source₁.removedRoot = source₂.removedRoot)
    (hcore : source₁.germ.coreRoot = source₂.germ.coreRoot)
    (hexternal : source₁.germ.externalRoot = source₂.germ.externalRoot)
    (hrecovery : source₁.germ.recovery = source₂.germ.recovery)
    (hamplitude : source₁.germ.amplitude = source₂.germ.amplitude)
    (htangent : source₁.germ.tangent = source₂.germ.tangent)
    (hcoprime₁ : IsCoprime (source₁.P source₁.parameter)
      (source₁.Q source₁.parameter))
    (hcoprime₂ : IsCoprime (source₂.P source₂.parameter)
      (source₂.Q source₂.parameter)) :
    twoRestartCurrentIntrinsicPhysicalJointReturn source₁ hcoprime₁ =
      twoRestartCurrentIntrinsicPhysicalJointReturn source₂ hcoprime₂ := by
  cases source₁
  cases source₂
  casesm* ScalarHopfLeadingGerm _
  dsimp only at hparameter hP hQ hC0 hremoved hcore hexternal hrecovery hamplitude htangent
  cases hparameter
  cases hP
  cases hQ
  cases hC0
  cases hremoved
  cases hcore
  cases hexternal
  cases hrecovery
  cases hamplitude
  cases htangent
  rfl

/-- Direct projection to the common omitted-root data avoids comparing two
constructed Hopf packages before reducing their projections. -/
private theorem twoRestartSuccessor_removedRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    {germ : SpectralDisplacedAnalyticFullRootGerm source point}
    (carrier : SpectralDisplacedCarrierNeighborhood germ)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter))
    (hqTwo : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo qa j)
      (point.parameter, germ.recovery point.parameter)) :
    (carrier.toHopfConfiguration beta qTwo hbeta hqTwo).removedRoot =
      germ.removedRoot := by
  rfl

/-- Changing only the stored quadratic germs leaves the physical
return and its extracted quadratic coefficients unchanged. Prove this before
substituting the extracted derivatives themselves for the new germs, so the
kernel does not repeatedly reduce those large substituted expressions. -/
private theorem twoRestartSuccessor_physicalJointReturn_eq
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    {germ : SpectralDisplacedAnalyticFullRootGerm source point}
    (carrier : SpectralDisplacedCarrierNeighborhood germ)
    (beta₁ : ℝ × ℝ → ℝ)
    (qTwo₁ : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta₁ : AnalyticAt ℝ beta₁
      (point.parameter, germ.recovery point.parameter))
    (hqTwo₁ : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo₁ qa j)
      (point.parameter, germ.recovery point.parameter))
    (beta₂ : ℝ × ℝ → ℝ)
    (qTwo₂ : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta₂ : AnalyticAt ℝ beta₂
      (point.parameter, germ.recovery point.parameter))
    (hqTwo₂ : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo₂ qa j)
      (point.parameter, germ.recovery point.parameter)) :
    let source₁ := carrier.toHopfConfiguration beta₁ qTwo₁ hbeta₁ hqTwo₁
    let source₂ := carrier.toHopfConfiguration beta₂ qTwo₂ hbeta₂ hqTwo₂
    ∀ (hcoprime₁ : IsCoprime (source₁.P source₁.parameter)
        (source₁.Q source₁.parameter))
      (hcoprime₂ : IsCoprime (source₂.P source₂.parameter)
        (source₂.Q source₂.parameter)),
      twoRestartCurrentIntrinsicPhysicalJointReturn source₁ hcoprime₁ =
        twoRestartCurrentIntrinsicPhysicalJointReturn source₂ hcoprime₂ := by
  intro source₁ source₂ hcoprime₁ hcoprime₂
  have hg₁ : source₁.germ = germ.leadingGerm beta₁ qTwo₁ :=
    carrier.toHopfConfiguration_germ beta₁ qTwo₁ hbeta₁ hqTwo₁
  have hg₂ : source₂.germ = germ.leadingGerm beta₂ qTwo₂ :=
    carrier.toHopfConfiguration_germ beta₂ qTwo₂ hbeta₂ hqTwo₂
  refine twoRestartPhysicalJointReturn_congr_data source₁ source₂
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcoprime₁ hcoprime₂
  · exact (carrier.toHopfConfiguration_parameter beta₁ qTwo₁ hbeta₁ hqTwo₁).trans
      (carrier.toHopfConfiguration_parameter beta₂ qTwo₂ hbeta₂ hqTwo₂).symm
  · exact (carrier.toHopfConfiguration_P beta₁ qTwo₁ hbeta₁ hqTwo₁).trans
      (carrier.toHopfConfiguration_P beta₂ qTwo₂ hbeta₂ hqTwo₂).symm
  · exact (carrier.toHopfConfiguration_Q beta₁ qTwo₁ hbeta₁ hqTwo₁).trans
      (carrier.toHopfConfiguration_Q beta₂ qTwo₂ hbeta₂ hqTwo₂).symm
  · exact (carrier.toHopfConfiguration_C0 beta₁ qTwo₁ hbeta₁ hqTwo₁).trans
      (carrier.toHopfConfiguration_C0 beta₂ qTwo₂ hbeta₂ hqTwo₂).symm
  · exact (twoRestartSuccessor_removedRoot carrier
      beta₁ qTwo₁ hbeta₁ hqTwo₁).trans
      (twoRestartSuccessor_removedRoot carrier
        beta₂ qTwo₂ hbeta₂ hqTwo₂).symm
  · rw [hg₁, hg₂]
    rfl
  · rw [hg₁, hg₂]
    rfl
  · rw [hg₁, hg₂]
    rfl
  · rw [hg₁, hg₂]
    rfl
  · rw [hg₁, hg₂]
    rfl

private theorem twoRestartSuccessor_extractedQuadratic_eq
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    {germ : SpectralDisplacedAnalyticFullRootGerm source point}
    (carrier : SpectralDisplacedCarrierNeighborhood germ)
    (beta₁ : ℝ × ℝ → ℝ)
    (qTwo₁ : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta₁ : AnalyticAt ℝ beta₁
      (point.parameter, germ.recovery point.parameter))
    (hqTwo₁ : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo₁ qa j)
      (point.parameter, germ.recovery point.parameter))
    (beta₂ : ℝ × ℝ → ℝ)
    (qTwo₂ : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ)
    (hbeta₂ : AnalyticAt ℝ beta₂
      (point.parameter, germ.recovery point.parameter))
    (hqTwo₂ : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo₂ qa j)
      (point.parameter, germ.recovery point.parameter)) :
    let source₁ := carrier.toHopfConfiguration beta₁ qTwo₁ hbeta₁ hqTwo₁
    let source₂ := carrier.toHopfConfiguration beta₂ qTwo₂ hbeta₂ hqTwo₂
    ∀ (hcoprime₁ : IsCoprime (source₁.P source₁.parameter)
        (source₁.Q source₁.parameter))
      (hcoprime₂ : IsCoprime (source₂.P source₂.parameter)
        (source₂.Q source₂.parameter)),
      twoRestartActualBetaOfJointReturn source₁
          (twoRestartCurrentIntrinsicPhysicalJointReturn source₁ hcoprime₁) =
        twoRestartActualBetaOfJointReturn source₂
          (twoRestartCurrentIntrinsicPhysicalJointReturn source₂ hcoprime₂) ∧
      twoRestartActualQTwoOfJointReturn source₁
          (twoRestartCurrentIntrinsicPhysicalJointReturn source₁ hcoprime₁) =
        twoRestartActualQTwoOfJointReturn source₂
          (twoRestartCurrentIntrinsicPhysicalJointReturn source₂ hcoprime₂) := by
  intro source₁ source₂ hcoprime₁ hcoprime₂
  have hreturn := twoRestartSuccessor_physicalJointReturn_eq
    carrier beta₁ qTwo₁ hbeta₁ hqTwo₁ beta₂ qTwo₂ hbeta₂ hqTwo₂
    hcoprime₁ hcoprime₂
  have hg₁ : source₁.germ = germ.leadingGerm beta₁ qTwo₁ :=
    carrier.toHopfConfiguration_germ beta₁ qTwo₁ hbeta₁ hqTwo₁
  have hg₂ : source₂.germ = germ.leadingGerm beta₂ qTwo₂ :=
    carrier.toHopfConfiguration_germ beta₂ qTwo₂ hbeta₂ hqTwo₂
  have hbase : twoRestartQuadraticCoefficientBase source₁ =
      twoRestartQuadraticCoefficientBase source₂ := by
    funext qa
    unfold twoRestartQuadraticCoefficientBase
    rw [hg₁, hg₂]
    rfl
  have hnormal : twoRestartIntrinsicNormalDirection source₁ =
      twoRestartIntrinsicNormalDirection source₂ := by
    unfold twoRestartIntrinsicNormalDirection
    rfl
  constructor
  · funext qa
    unfold twoRestartActualBetaOfJointReturn
      twoRestartJointReturnSecondNormalDerivative
    rw [hreturn, hbase, hnormal]
  · funext qa j
    unfold twoRestartActualQTwoOfJointReturn
      twoRestartJointReturnSecondNormalDerivative
    rw [hreturn, hbase, hnormal]

/-- Every realized regular configuration of restart length
at least four has a realized regular successor. -/
theorem twoRestartRealizedRegularHopfOneStepPersistence_proved :
    TwoRestartRealizedRegularHopfOneStepPersistence := by
  intro r _hr configuration
  let regular := configuration.regular
  obtain ⟨point, hregular⟩ :=
    regular.exists_regularPositiveHopfElevationPoint
  let germ := spectralDisplacedAnalyticFullRootGermOfPoint
    regular.source point
  let carrier : SpectralDisplacedCarrierNeighborhood germ :=
    Classical.choice germ.exists_carrierNeighborhood
  let betaZero : ℝ × ℝ → ℝ := fun _ ↦ 0
  let qTwoZero : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ := fun _ _ ↦ 0
  have hbetaZero : AnalyticAt ℝ betaZero
      (point.parameter, germ.recovery point.parameter) := analyticAt_const
  have hqTwoZero : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwoZero qa j)
      (point.parameter, germ.recovery point.parameter) := by
    intro j
    exact analyticAt_const
  let provisionalSource := carrier.toHopfConfiguration
    betaZero qTwoZero hbetaZero hqTwoZero
  let provisionalStep : SpectralElevatableHopfOneStep regular.source :=
    carrier.toOneStep provisionalSource (by
      simpa [provisionalSource]) (by
      simpa [provisionalSource]) (by
      simpa [provisionalSource])
  let provisionalRegularStep : TwoRestartRegularHopfOneStep regular :=
    TwoRestartRegularHopfOneStep.of_selectedPoint
      regular point hregular provisionalStep (by rfl) (by rfl)
  let provisionalRegular := provisionalRegularStep.target
  let provisionalReturn :=
    twoRestartCurrentIntrinsicPhysicalJointReturn
      provisionalRegular.source provisionalRegular.phase_coprime
  have hprovisionalReturn : AnalyticAt ℝ provisionalReturn
      (provisionalRegular.source.parameter,
        provisionalRegular.source.germ.equilibrium
          provisionalRegular.source.restart_ge_two
          provisionalRegular.source.parameter) := by
    simpa [provisionalReturn] using
      twoRestartCurrentIntrinsicPhysicalJointReturn_analyticAt_base
        provisionalRegular
  have hprovisionalParameter : provisionalRegular.source.parameter =
      point.parameter := by
    change provisionalSource.parameter = point.parameter
    exact carrier.toHopfConfiguration_parameter
      betaZero qTwoZero hbetaZero hqTwoZero
  have hprovisionalGerm : provisionalRegular.source.germ =
      germ.leadingGerm betaZero qTwoZero := by
    change provisionalSource.germ = germ.leadingGerm betaZero qTwoZero
    exact carrier.toHopfConfiguration_germ
      betaZero qTwoZero hbetaZero hqTwoZero
  let beta : ℝ × ℝ → ℝ :=
    twoRestartActualBetaOfJointReturn
      provisionalRegular.source provisionalReturn
  let qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ :=
    twoRestartActualQTwoOfJointReturn
      provisionalRegular.source provisionalReturn
  have hbeta : AnalyticAt ℝ beta
      (point.parameter, germ.recovery point.parameter) := by
    have h := twoRestartActualBetaOfJointReturn_analyticAt
      provisionalRegular.source hprovisionalReturn
    change AnalyticAt ℝ
      (twoRestartActualBetaOfJointReturn
        provisionalRegular.source provisionalReturn)
      (point.parameter, germ.recovery point.parameter)
    convert h using 1
    apply Prod.ext
    · exact hprovisionalParameter.symm
    ·
      rw [hprovisionalParameter, hprovisionalGerm]
      rfl
  have hqTwo : ∀ j, AnalyticAt ℝ (fun qa ↦ qTwo qa j)
      (point.parameter, germ.recovery point.parameter) := by
    intro j
    have h := twoRestartActualQTwoOfJointReturn_analyticAt
      provisionalRegular.source hprovisionalReturn j
    change AnalyticAt ℝ
      (fun qa ↦ twoRestartActualQTwoOfJointReturn
        provisionalRegular.source provisionalReturn qa j)
      (point.parameter, germ.recovery point.parameter)
    convert h using 1
    apply Prod.ext
    · exact hprovisionalParameter.symm
    ·
      rw [hprovisionalParameter, hprovisionalGerm]
      rfl
  let targetSource := carrier.toHopfConfiguration beta qTwo hbeta hqTwo
  let step : SpectralElevatableHopfOneStep regular.source :=
    carrier.toOneStep targetSource (by
      simpa [targetSource]) (by
      simpa [targetSource]) (by
      simpa [targetSource])
  let regularStep : TwoRestartRegularHopfOneStep regular :=
    TwoRestartRegularHopfOneStep.of_selectedPoint
      regular point hregular step (by rfl) (by rfl)
  let targetRegular := regularStep.target
  have htargetReturn : AnalyticAt ℝ
      (twoRestartCurrentIntrinsicPhysicalJointReturn
        targetRegular.source targetRegular.phase_coprime)
      (targetRegular.source.parameter,
        targetRegular.source.germ.equilibrium
          targetRegular.source.restart_ge_two
          targetRegular.source.parameter) :=
    twoRestartCurrentIntrinsicPhysicalJointReturn_analyticAt_base
      targetRegular
  have hjets := twoRestartSuccessor_extractedQuadratic_eq
    carrier betaZero qTwoZero hbetaZero hqTwoZero beta qTwo hbeta hqTwo
    provisionalRegular.phase_coprime targetRegular.phase_coprime
  refine ⟨{
    regularStep := regularStep
    targetQuadraticJet := {
      jointReturn_analyticAt := htargetReturn
      beta_eventuallyEq := Filter.Eventually.of_forall (fun qa ↦ ?_)
      qTwo_eventuallyEq := Filter.Eventually.of_forall (fun qa ↦ ?_) } }⟩
  · exact congrFun hjets.1 qa
  · exact congrFun hjets.2 qa

end

end ProofProject
