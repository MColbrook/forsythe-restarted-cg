module

public import ProofProject.RestartFourCurrentIntrinsicCoefficientGerm
public import ProofProject.RestartFourPhaseFixedSheetRegularGerm

@[expose] public section


/-!
# Exact current-chart return on the local fixed sheet
-/

namespace ProofProject

noncomputable section

open Filter

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)

set_option maxHeartbeats 1200000 in
/-- Near the certified equilibrium, the current-parameter return
is the identity on `U = E₋ = E₊ = 0`. -/
theorem restartFourCurrentCertifiedIntrinsicScalarReturn_eventually_fixedSheet
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qz in nhds
        (d.qStar, restartFourLeadingEquilibrium d d.qStar),
      qz.2 1 = 0 → qz.2 5 = 0 → qz.2 6 = 0 →
        restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2 =
          qz.2 := by
  let p : RestartFourParameterState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  let pP : RestartFourParameterCoefficientState :=
    (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar))
  let F := restartFourCurrentIntrinsicScalarToCoefficientJoint hd
  have hF : Tendsto F (nhds p) (nhds pP) := by
    have ht :=
      (restartFourCurrentIntrinsicScalarToCoefficientJoint_analyticAt hd).continuousAt
    change Tendsto F (nhds p) (nhds (F p)) at ht
    rw [show F p = pP by
      simpa only [F, p, pP] using
        restartFourCurrentIntrinsicScalarToCoefficientJoint_base hd] at ht
    exact ht
  have eRegular : ∀ᶠ qz in nhds p,
      (restartFourPhaseCoordinateMap d (F qz).1 (F qz).2).2 0 = 0 →
        RestartFourPhaseFixedSheetRegularData d (F qz) :=
    hF.eventually (restartFourPhaseFixedSheetRegularData_eventually hd)
  have eTarget : ∀ᶠ qz in nhds p,
      restartFourCurrentIntrinsicScalarPhaseJoint d qz ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).target := by
    simpa only [p] using
      restartFourCurrentIntrinsicScalarPhaseJoint_eventually_mem_target hd
  change ∀ᶠ qz in nhds p, _
  filter_upwards [eRegular, eTarget] with qz hregular htarget
  intro hz1 hz5 hz6
  let qc := F qz
  have hright : restartFourPhaseCoordinateMap d qc.1 qc.2 =
      (restartFourCurrentIntrinsicScalarPhaseJoint d qz).2 := by
    simpa only [qc, F,
      restartFourCurrentIntrinsicScalarToCoefficientJoint,
      restartFourCurrentIntrinsicScalarPhaseJoint] using
      restartFourCurrentPhaseCoordinateInverse_right_inv hd htarget
  have hphaseZero :
      (restartFourCurrentIntrinsicScalarPhaseJoint d qz).2.2 0 = 0 := by
    simpa [restartFourCurrentIntrinsicScalarPhaseJoint,
      restartFourIntrinsicPhaseState,
      restartFourCurrentIntrinsicScalarToRawState] using hz1
  have hnormal :
      (restartFourPhaseCoordinateMap d qc.1 qc.2).2 0 = 0 :=
    (congrArg (fun y : RestartFourPhaseCoefficientState ↦ y.2 0)
      hright).trans hphaseZero
  have hdata : RestartFourPhaseFixedSheetRegularData d qc := by
    exact hregular (by simpa only [qc] using hnormal)
  apply restartFourCurrentCertifiedIntrinsicScalarReturn_fixedSheet_general
    hd hdata.regular.first.core_injective hz1 hz5 hz6
  · simpa only [qc, F,
      restartFourCurrentIntrinsicScalarToCoefficientJoint,
      restartFourCurrentIntrinsicScalarPhaseJoint] using htarget
  · simpa only [qc, F,
      restartFourCurrentIntrinsicScalarToCoefficientJoint] using
      hdata.regular
  · simpa only [qc, F,
      restartFourCurrentIntrinsicScalarToCoefficientJoint] using hdata.zero
  · simpa only [qc, F,
      restartFourCurrentIntrinsicScalarToCoefficientJoint] using
      hdata.zeroNext

end

end ProofProject
