module

public import ProofProject.RestartFourCurrentIntrinsicFixedSheetGerm

@[expose] public section


/-!
# Tangential jets of the current intrinsic fixed sheet

The current-parameter return is the identity when the intrinsic
normal and the two external coordinates vanish. This module gives the
corresponding first- and second-jet identities after precomposition with the
linear projection onto that sheet.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)

/-- Set the intrinsic normal and the two external coordinates to zero. -/
def restartFourCurrentFixedSheetProjection
    (qz : RestartFourParameterState) : RestartFourParameterState :=
  (qz.1, ![qz.2 0, 0, qz.2 2, qz.2 3, qz.2 4, 0, 0])

/-- The state component of the fixed-sheet projection. -/
def restartFourCurrentFixedSheetStateProjection
    (qz : RestartFourParameterState) : RestartFourState :=
  (restartFourCurrentFixedSheetProjection qz).2

/-- The state projection as a linear map. -/
def restartFourCurrentFixedSheetStateProjectionLinear :
    RestartFourParameterState →ₗ[ℝ] RestartFourState where
  toFun := restartFourCurrentFixedSheetStateProjection
  map_add' x y := by
    funext i
    fin_cases i <;>
      simp [restartFourCurrentFixedSheetStateProjection,
        restartFourCurrentFixedSheetProjection]
  map_smul' c x := by
    funext i
    fin_cases i <;>
      simp [restartFourCurrentFixedSheetStateProjection,
        restartFourCurrentFixedSheetProjection]

/-- The continuous linear fixed-sheet state projection. -/
noncomputable def restartFourCurrentFixedSheetStateProjectionCLM :
    RestartFourParameterState →L[ℝ] RestartFourState :=
  restartFourCurrentFixedSheetStateProjectionLinear.toContinuousLinearMap

@[simp]
theorem restartFourCurrentFixedSheetStateProjectionCLM_apply
    (qz : RestartFourParameterState) :
    restartFourCurrentFixedSheetStateProjectionCLM qz =
      restartFourCurrentFixedSheetStateProjection qz := by
  rfl

theorem restartFourCurrentFixedSheetStateProjection_hasFDerivAt
    (qz : RestartFourParameterState) :
    HasFDerivAt restartFourCurrentFixedSheetStateProjection
      restartFourCurrentFixedSheetStateProjectionCLM qz := by
  change HasFDerivAt
    (restartFourCurrentFixedSheetStateProjectionCLM :
      RestartFourParameterState → RestartFourState)
    restartFourCurrentFixedSheetStateProjectionCLM qz
  exact restartFourCurrentFixedSheetStateProjectionCLM.hasFDerivAt

@[simp]
theorem restartFourCurrentFixedSheetStateProjection_fderiv
    (qz : RestartFourParameterState) :
    fderiv ℝ restartFourCurrentFixedSheetStateProjection qz =
      restartFourCurrentFixedSheetStateProjectionCLM :=
  (restartFourCurrentFixedSheetStateProjection_hasFDerivAt qz).fderiv

@[simp]
theorem restartFourCurrentFixedSheetStateProjection_secondFDeriv
    (qz : RestartFourParameterState) :
    fderiv ℝ (fderiv ℝ restartFourCurrentFixedSheetStateProjection) qz = 0 := by
  have hconstant :
      fderiv ℝ restartFourCurrentFixedSheetStateProjection =
        fun _ : RestartFourParameterState ↦
          restartFourCurrentFixedSheetStateProjectionCLM := by
    funext x
    exact restartFourCurrentFixedSheetStateProjection_fderiv x
  rw [hconstant]
  simp

@[simp]
theorem restartFourCurrentFixedSheetProjection_base
    (d : RestartFourAlgebraicData) :
    restartFourCurrentFixedSheetProjection
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) =
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;>
      simp [restartFourCurrentFixedSheetProjection,
        restartFourLeadingEquilibrium]

theorem restartFourCurrentFixedSheetProjection_continuous :
    Continuous restartFourCurrentFixedSheetProjection := by
  unfold restartFourCurrentFixedSheetProjection
  fun_prop

/-- Restriction of the current return to the linear fixed-sheet
projection. -/
def restartFourCurrentCertifiedIntrinsicFixedSheetRestriction
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qz : RestartFourParameterState) : RestartFourState :=
  restartFourCurrentCertifiedIntrinsicScalarReturn d hd
    (restartFourCurrentFixedSheetProjection qz).1
    (restartFourCurrentFixedSheetProjection qz).2

/-- As germs at the certified point, the restricted return is exactly the
state projection. -/
theorem restartFourCurrentCertifiedIntrinsicFixedSheetRestriction_eventuallyEq
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd =ᶠ[
        nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)]
      restartFourCurrentFixedSheetStateProjection := by
  let p : RestartFourParameterState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  have ht : Tendsto restartFourCurrentFixedSheetProjection
      (nhds p) (nhds p) := by
    have hc : Tendsto restartFourCurrentFixedSheetProjection
        (nhds p) (nhds (restartFourCurrentFixedSheetProjection p)) :=
      restartFourCurrentFixedSheetProjection_continuous.continuousAt
    rw [restartFourCurrentFixedSheetProjection_base] at hc
    exact hc
  have hfixed := ht.eventually
    (restartFourCurrentCertifiedIntrinsicScalarReturn_eventually_fixedSheet hd)
  filter_upwards [hfixed] with qz hqz
  apply hqz
  · rfl
  · rfl
  · rfl

/-- First tangential jet of the return. -/
theorem restartFourCurrentCertifiedIntrinsicFixedSheetRestriction_fderiv :
    {d : RestartFourAlgebraicData} →
    (hd : IsRestartFourAlgebraicHopfCertificate d) →
    fderiv ℝ
        (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd)
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) =
      fderiv ℝ restartFourCurrentFixedSheetStateProjection
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  intro d hd
  exact (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction_eventuallyEq
    hd).fderiv_eq

/-- Explicit first tangential jet: the parameter component is discarded and
the three tangent state components are returned unchanged. -/
theorem restartFourCurrentCertifiedIntrinsicFixedSheetRestriction_fderiv_apply
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (v : RestartFourParameterState) :
    (fderiv ℝ
        (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd)
        (d.qStar, restartFourLeadingEquilibrium d d.qStar)) v =
      ![v.2 0, 0, v.2 2, v.2 3, v.2 4, 0, 0] := by
  rw [restartFourCurrentCertifiedIntrinsicFixedSheetRestriction_fderiv hd,
    restartFourCurrentFixedSheetStateProjection_fderiv]
  rfl

/-- Second tangential jet of the return. -/
theorem restartFourCurrentCertifiedIntrinsicFixedSheetRestriction_secondFDeriv :
    {d : RestartFourAlgebraicData} →
    (hd : IsRestartFourAlgebraicHopfCertificate d) →
    fderiv ℝ
        (fderiv ℝ
          (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd))
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) =
      fderiv ℝ (fderiv ℝ restartFourCurrentFixedSheetStateProjection)
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  intro d hd
  exact ((restartFourCurrentCertifiedIntrinsicFixedSheetRestriction_eventuallyEq
    hd).fderiv).fderiv_eq

/-- The complete second tangential jet of the restricted return vanishes. -/
theorem restartFourCurrentCertifiedIntrinsicFixedSheetRestriction_secondFDeriv_eq_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    fderiv ℝ
        (fderiv ℝ
          (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd))
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) = 0 := by
  rw [restartFourCurrentCertifiedIntrinsicFixedSheetRestriction_secondFDeriv hd,
    restartFourCurrentFixedSheetStateProjection_secondFDeriv]

end

end ProofProject
