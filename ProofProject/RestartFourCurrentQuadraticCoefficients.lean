module

public import ProofProject.RestartFourCurrentIntrinsicJointReturn
public import ProofProject.RestartFourActualCenteredHopfShootingBranch

@[expose] public section


/-!
# Quadratic coefficients and Hopf branch for the current intrinsic chart

The current-parameter chart is
the chart used by the exact rescaled return. Its quadratic coefficients are
therefore defined directly from the second pure-normal derivative of that
same current return. This makes the quadratic Taylor coefficient an exact
definition and removes a chart-comparison obligation from the shadowing
argument.
-/

namespace ProofProject

noncomputable section

open Filter Set

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)

/-- The current intrinsic return with parameter and state bundled. -/
def restartFourCurrentIntrinsicJointChartReturn
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qz : RestartFourParameterState) : RestartFourState :=
  restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2

/-- The pure intrinsic-normal direction in parameter-state space. -/
def restartFourCurrentIntrinsicNormalDirection :
    RestartFourParameterState :=
  (0, fun i ↦ if i = (1 : Fin 7) then 1 else 0)

/-- Second pure-normal derivative of the current intrinsic return. -/
def restartFourCurrentIntrinsicReturnSecondNormalDerivative
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qz : RestartFourParameterState) : RestartFourState :=
  (fderiv ℝ
      (fderiv ℝ (restartFourCurrentIntrinsicJointChartReturn d hd)) qz)
    restartFourCurrentIntrinsicNormalDirection
    restartFourCurrentIntrinsicNormalDirection

/-- Current fixed-sheet scalar state with freely varying recovery root. -/
def restartFourCurrentQuadraticCoefficientBase
    (d : RestartFourAlgebraicData) (qa : ℝ × ℝ) :
    RestartFourParameterState :=
  (qa.1, restartFourAffineFixedSheetState
    (restartFourCriticalB d qa.1) qa.2)

/-- Actual `u²` coefficient in the current normal component. -/
def restartFourCurrentActualBeta
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) : ℝ :=
  (2 : ℝ)⁻¹ *
    restartFourCurrentIntrinsicReturnSecondNormalDerivative d hd
      (restartFourCurrentQuadraticCoefficientBase d qa) 1

/-- Actual `u²` coefficients in the three current tangent components. -/
def restartFourCurrentActualQTwo
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) : Fin 3 → ℝ :=
  ![(2 : ℝ)⁻¹ *
      restartFourCurrentIntrinsicReturnSecondNormalDerivative d hd
        (restartFourCurrentQuadraticCoefficientBase d qa) 2,
    (2 : ℝ)⁻¹ *
      restartFourCurrentIntrinsicReturnSecondNormalDerivative d hd
        (restartFourCurrentQuadraticCoefficientBase d qa) 3,
    (2 : ℝ)⁻¹ *
      restartFourCurrentIntrinsicReturnSecondNormalDerivative d hd
        (restartFourCurrentQuadraticCoefficientBase d qa) 4]

theorem restartFourCurrentQuadraticCoefficientBase_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentQuadraticCoefficientBase d)
      (d.qStar, d.alpha d.qStar) := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  have hq : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.1) p := analyticAt_fst
  have ha : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.2) p := analyticAt_snd
  have hb (j : Fin 3) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ restartFourCriticalB d qa.1 j) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCriticalB d q j) ∘
        fun qa : ℝ × ℝ ↦ qa.1) p
    exact (restartFourCriticalB_analyticAt_of_certificate hd j).comp
      (f := fun qa : ℝ × ℝ ↦ qa.1) hq
  have hstate : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2) p := by
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · simpa [restartFourAffineFixedSheetState] using ha
    · simpa [restartFourAffineFixedSheetState] using analyticAt_const
    · simpa [restartFourAffineFixedSheetState] using hb 0
    · simpa [restartFourAffineFixedSheetState] using hb 1
    · simpa [restartFourAffineFixedSheetState] using hb 2
    · simpa [restartFourAffineFixedSheetState] using analyticAt_const
    · simpa [restartFourAffineFixedSheetState] using analyticAt_const
  exact hq.prod hstate

/-- The second current pure-normal derivative is analytic along the local
fixed sheet. -/
theorem restartFourCurrentIntrinsicReturnSecondNormalDerivative_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        restartFourCurrentIntrinsicReturnSecondNormalDerivative d hd
          (restartFourCurrentQuadraticCoefficientBase d qa))
      (d.qStar, d.alpha d.qStar) := by
  let p : RestartFourParameterState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  have hreturn : AnalyticAt ℝ
      (restartFourCurrentIntrinsicJointChartReturn d hd) p := by
    exact restartFourCurrentCertifiedIntrinsicScalarReturn_joint_analyticAt hd
  have hsecond := hreturn.fderiv.fderiv
  let evalOuter :
      (RestartFourParameterState →L[ℝ]
        (RestartFourParameterState →L[ℝ] RestartFourState)) →L[ℝ]
          (RestartFourParameterState →L[ℝ] RestartFourState) :=
    ContinuousLinearMap.apply ℝ
      (RestartFourParameterState →L[ℝ] RestartFourState)
      restartFourCurrentIntrinsicNormalDirection
  let evalInner :
      (RestartFourParameterState →L[ℝ] RestartFourState) →L[ℝ]
        RestartFourState :=
    ContinuousLinearMap.apply ℝ RestartFourState
      restartFourCurrentIntrinsicNormalDirection
  have hevalOuter : AnalyticAt ℝ
      (fun x ↦ evalOuter
        (fderiv ℝ
          (fderiv ℝ (restartFourCurrentIntrinsicJointChartReturn d hd)) x))
      p := by
    change AnalyticAt ℝ
      (evalOuter ∘ fderiv ℝ
        (fderiv ℝ (restartFourCurrentIntrinsicJointChartReturn d hd))) p
    exact (evalOuter.analyticAt _).comp hsecond
  have heval : AnalyticAt ℝ
      (restartFourCurrentIntrinsicReturnSecondNormalDerivative d hd) p := by
    change AnalyticAt ℝ
      (evalInner ∘ fun x ↦ evalOuter
        (fderiv ℝ
          (fderiv ℝ (restartFourCurrentIntrinsicJointChartReturn d hd)) x)) p
    exact (evalInner.analyticAt _).comp hevalOuter
  have hbase := restartFourCurrentQuadraticCoefficientBase_analyticAt hd
  apply heval.comp_of_eq hbase
  dsimp [p]
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;>
      simp [restartFourCurrentQuadraticCoefficientBase,
        restartFourAffineFixedSheetState, restartFourLeadingEquilibrium]

theorem restartFourCurrentActualBeta_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentActualBeta d hd)
      (d.qStar, d.alpha d.qStar) := by
  have hsecond :=
    restartFourCurrentIntrinsicReturnSecondNormalDerivative_analyticAt hd
  let proj : RestartFourState →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (1 : Fin 7)
  have hcoord : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        restartFourCurrentIntrinsicReturnSecondNormalDerivative d hd
          (restartFourCurrentQuadraticCoefficientBase d qa) 1)
      (d.qStar, d.alpha d.qStar) := by
    change AnalyticAt ℝ
      (proj ∘ fun qa : ℝ × ℝ ↦
        restartFourCurrentIntrinsicReturnSecondNormalDerivative d hd
          (restartFourCurrentQuadraticCoefficientBase d qa)) _
    exact (proj.analyticAt _).comp hsecond
  exact analyticAt_const.mul hcoord

theorem restartFourCurrentActualQTwo_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (j : Fin 3) :
    AnalyticAt ℝ (fun qa ↦ restartFourCurrentActualQTwo d hd qa j)
      (d.qStar, d.alpha d.qStar) := by
  have hsecond :=
    restartFourCurrentIntrinsicReturnSecondNormalDerivative_analyticAt hd
  have hcoord (i : Fin 7) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        restartFourCurrentIntrinsicReturnSecondNormalDerivative d hd
          (restartFourCurrentQuadraticCoefficientBase d qa) i)
      (d.qStar, d.alpha d.qStar) := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ
      (proj ∘ fun qa : ℝ × ℝ ↦
        restartFourCurrentIntrinsicReturnSecondNormalDerivative d hd
          (restartFourCurrentQuadraticCoefficientBase d qa)) _
    exact (proj.analyticAt _).comp hsecond
  fin_cases j
  · exact analyticAt_const.mul (hcoord 2)
  · exact analyticAt_const.mul (hcoord 3)
  · exact analyticAt_const.mul (hcoord 4)

/-- Periodic Hopf branch specialized to the exact quadratic coefficients of
the current chart. -/
abbrev RestartFourCurrentActualHopfBranch
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :=
  RestartFourActualCenteredHopfShootingBranch d hd
    (restartFourCurrentActualBeta d hd)
    (restartFourCurrentActualQTwo d hd)
    (restartFourCurrentActualBeta_analyticAt hd)
    (restartFourCurrentActualQTwo_analyticAt hd)

def restartFourCurrentActualHopfBranch
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    RestartFourCurrentActualHopfBranch d hd :=
  restartFourActualCenteredHopfShootingBranch d hd
    (restartFourCurrentActualBeta d hd)
    (restartFourCurrentActualQTwo d hd)
    (restartFourCurrentActualBeta_analyticAt hd)
    (restartFourCurrentActualQTwo_analyticAt hd)

theorem restartFourCurrentActualHopfBranch_eventually_nonconstant
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ r in nhdsWithin 0 ({0} : Set ℝ)ᶜ,
      (restartFourCurrentActualHopfBranch d hd).picardProfile r
          restartFourHopfPhaseZero 0 ≠
        (restartFourCurrentActualHopfBranch d hd).picardProfile r
          restartFourHopfPhaseHalf 0 := by
  exact restartFourActualCenteredHopfShootingBranch_eventually_nonconstant
    hd
    (restartFourCurrentActualBeta d hd)
    (restartFourCurrentActualQTwo d hd)
    (restartFourCurrentActualBeta_analyticAt hd)
    (restartFourCurrentActualQTwo_analyticAt hd)

end

end ProofProject
