module

public import ProofProject.TwoRestartQuadraticJetGermTransport
public import ProofProject.SpectralRestartFourActualConfiguration

@[expose] public section


/-!
# Restart-four realization of the source-independent jet interface

The restart-four carrier stores the quadratic coefficients extracted from
its current intrinsic return. Here we identify its concrete direction and
moving fixed sheet with the degree-uniform definitions, packaging the
coefficients as a `TwoRestartQuadraticJetRealization`.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- At restart four the degree-uniform intrinsic-normal direction is the
original seven-coordinate direction. -/
theorem restartFourCurrentActual_intrinsicNormalDirection_eq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    twoRestartIntrinsicNormalDirection source =
      restartFourCurrentIntrinsicNormalDirection := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;>
      simp [twoRestartIntrinsicNormalDirection,
        restartFourCurrentIntrinsicNormalDirection,
        scalarHopfStateJoin_four]

/-- At restart four the degree-uniform moving fixed sheet is the original
affine fixed sheet used to define the certified quadratic coefficients. -/
theorem restartFourCurrentActual_quadraticCoefficientBase_eq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (qa : ℝ × ℝ) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    twoRestartQuadraticCoefficientBase source qa =
      restartFourCurrentQuadraticCoefficientBase d qa := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;>
      simp [twoRestartQuadraticCoefficientBase,
        restartFourCurrentQuadraticCoefficientBase,
        restartFourAffineFixedSheetState, scalarHopfStateJoin_four,
        restartFourCurrentActualSpectralConfiguration,
        restartFourCurrentActualScalarHopfLeadingGerm,
        ScalarHopfLeadingGerm.withQuadratic,
        ScalarHopfLeadingGerm.criticalB, restartFourCriticalB,
        restartFourScalarHopfLeadingGerm]

/-- The generic second-normal derivative specializes to the certified
restart-four derivative, pointwise along the moving fixed sheet. -/
theorem restartFourCurrentActual_secondNormalDerivative_eq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (qa : ℝ × ℝ) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    twoRestartJointReturnSecondNormalDerivative source
        (restartFourCurrentIntrinsicJointChartReturn d hd)
        (twoRestartQuadraticCoefficientBase source qa) =
      restartFourCurrentIntrinsicReturnSecondNormalDerivative d hd
        (restartFourCurrentQuadraticCoefficientBase d qa) := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  dsimp only
  rw [restartFourCurrentActual_quadraticCoefficientBase_eq
    d hd halphaInterior qa]
  unfold twoRestartJointReturnSecondNormalDerivative
    restartFourCurrentIntrinsicReturnSecondNormalDerivative
  rw [restartFourCurrentActual_intrinsicNormalDirection_eq
    d hd halphaInterior]

/-- The restart-four carrier's stored `beta` is the generic
coefficient extracted from the certified intrinsic return. -/
theorem restartFourCurrentActual_beta_eq_actualBeta
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    source.germ.beta =
      twoRestartActualBetaOfJointReturn source
        (restartFourCurrentIntrinsicJointChartReturn d hd) := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  funext qa
  unfold twoRestartActualBetaOfJointReturn
  rw [restartFourCurrentActual_secondNormalDerivative_eq
    d hd halphaInterior qa]
  rfl

/-- The restart-four carrier's stored `qTwo` is the generic
coefficient vector extracted from the certified intrinsic return. -/
theorem restartFourCurrentActual_qTwo_eq_actualQTwo
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    source.germ.qTwo =
      twoRestartActualQTwoOfJointReturn source
        (restartFourCurrentIntrinsicJointChartReturn d hd) := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  funext qa j
  unfold twoRestartActualQTwoOfJointReturn
  rw [restartFourCurrentActual_secondNormalDerivative_eq
    d hd halphaInterior qa]
  fin_cases j <;> rfl

/-- The already-certified current intrinsic return realizes the generic
quadratic-jet interface of the actual restart-four source. -/
theorem restartFourCurrentActual_quadraticJetRealization
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    TwoRestartQuadraticJetRealization source
      (restartFourCurrentIntrinsicJointChartReturn d hd) := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  refine
    { jointReturn_analyticAt := ?_
      beta_eventuallyEq := ?_
      qTwo_eventuallyEq := ?_ }
  · have hbase := restartFourCurrentActual_quadraticCoefficientBase_eq
      d hd halphaInterior (d.qStar, d.alpha d.qStar)
    have hstate :
        source.germ.equilibrium source.restart_ge_two source.parameter =
          restartFourLeadingEquilibrium d d.qStar := by
      have h := congrArg Prod.snd hbase
      simpa [twoRestartQuadraticCoefficientBase,
        restartFourCurrentQuadraticCoefficientBase,
        restartFourLeadingEquilibrium, restartFourAffineFixedSheetState,
        ScalarHopfLeadingGerm.equilibrium, scalarHopfStateJoin_four, source,
        restartFourCurrentActualSpectralConfiguration,
        restartFourCurrentActualScalarHopfLeadingGerm,
        ScalarHopfLeadingGerm.withQuadratic,
        restartFourScalarHopfLeadingGerm] using h
    rw [hstate]
    exact restartFourCurrentCertifiedIntrinsicScalarReturn_joint_analyticAt hd
  · exact Filter.Eventually.of_forall fun _ ↦
      congrFun (restartFourCurrentActual_beta_eq_actualBeta
        d hd halphaInterior) _
  · exact Filter.Eventually.of_forall fun _ ↦
      congrFun (restartFourCurrentActual_qTwo_eq_actualQTwo
        d hd halphaInterior) _

end

end ProofProject
