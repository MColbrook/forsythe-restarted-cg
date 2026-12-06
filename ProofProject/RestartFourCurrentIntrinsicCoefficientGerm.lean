module

public import ProofProject.RestartFourPhaseOpenAnalyticPackage
public import ProofProject.RestartFourAnalyticHopfFamilySeed

@[expose] public section


/-!
# The current intrinsic scalar germ in coefficient coordinates
-/

namespace ProofProject

noncomputable section

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)

/-- The intrinsic phase point displayed by a scalar state at the current
spectral parameter. -/
def restartFourCurrentIntrinsicScalarPhaseJoint
    (d : RestartFourAlgebraicData)
    (qz : RestartFourParameterState) :
    ℝ × RestartFourPhaseCoefficientState :=
  (qz.1, restartFourIntrinsicPhaseState
    (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2))

/-- Pull the displayed intrinsic phase point back through the single joint
current-parameter inverse chart. -/
def restartFourCurrentIntrinsicScalarToCoefficientJoint
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qz : RestartFourParameterState) :
    RestartFourParameterCoefficientState :=
  (qz.1, restartFourCurrentPhaseCoordinateInverse hd qz.1
    (restartFourIntrinsicPhaseState
      (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2)))

set_option maxHeartbeats 1200000 in
theorem restartFourCurrentIntrinsicScalarPhaseJoint_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentIntrinsicScalarPhaseJoint d)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  let p : RestartFourParameterState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  have hq : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦ qz.1) p := analyticAt_fst
  have hz (i : Fin 7) : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦ qz.2 i) p := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hB (j : Fin 3) : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourCriticalB d qz.1 j) p := by
    change AnalyticAt ℝ
      ((fun q ↦ restartFourCriticalB d q j) ∘ Prod.fst) p
    exact (restartFourCriticalB_analyticAt_of_certificate hd j).comp
      (f := fun qz : RestartFourParameterState ↦ qz.1) hq
  have hH (n : ℕ) : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        (restartFourH d qz.1).coeff n) p := by
    change AnalyticAt ℝ
      ((fun q ↦ (restartFourH d q).coeff n) ∘ Prod.fst) p
    exact (restartFourH_coeff_analyticAt_of_certificate hd n).comp
      (f := fun qz : RestartFourParameterState ↦ qz.1) hq
  have hy : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourIntrinsicPhaseState
          (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2)) p := by
    change AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        (qz.2 0,
          ![qz.2 1,
            restartFourC + qz.2 2 - restartFourCriticalB d qz.1 0,
            (restartFourH d qz.1).coeff 0 + qz.2 3 -
              restartFourCriticalB d qz.1 1,
            (restartFourH d qz.1).coeff 1 + qz.2 4 -
              restartFourCriticalB d qz.1 2])) p
    apply (hz 0).prod
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · simpa using hz 1
    · exact (analyticAt_const.add (hz 2)).sub (hB 0)
    · exact ((hH 0).add (hz 3)).sub (hB 1)
    · exact ((hH 1).add (hz 4)).sub (hB 2)
  exact hq.prod hy

theorem restartFourCurrentIntrinsicScalarPhaseJoint_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentIntrinsicScalarPhaseJoint d
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) =
      restartFourPhaseCoordinateJointMap d
        (d.qStar,
          restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
  unfold restartFourCurrentIntrinsicScalarPhaseJoint
  rw [restartFourCurrentIntrinsicScalarToRawState_equilibrium]
  rw [restartFourIntrinsicLeadingEquilibrium,
    restartFourIntrinsicPhaseState_stateOfPhaseExternal]
  exact (restartFourPhaseCoordinateJointMap_base_eq_intrinsicBase hd).symm

theorem restartFourCurrentIntrinsicScalarToCoefficientJoint_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourCurrentIntrinsicScalarToCoefficientJoint hd
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) =
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
  apply Prod.ext
  · rfl
  · change restartFourCurrentPhaseCoordinateInverse hd d.qStar
        (restartFourCurrentIntrinsicScalarPhaseJoint d
          (d.qStar, restartFourLeadingEquilibrium d d.qStar)).2 = _
    rw [restartFourCurrentIntrinsicScalarPhaseJoint_base hd]
    exact restartFourCurrentPhaseCoordinateInverse_apply_map_base hd

set_option maxHeartbeats 1200000 in
theorem restartFourCurrentIntrinsicScalarToCoefficientJoint_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentIntrinsicScalarToCoefficientJoint hd)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  let p : RestartFourParameterState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  have hphase : AnalyticAt ℝ
      (restartFourCurrentIntrinsicScalarPhaseJoint d) p := by
    simpa only [p] using
      restartFourCurrentIntrinsicScalarPhaseJoint_analyticAt hd
  have hphaseBase :
      restartFourCurrentIntrinsicScalarPhaseJoint d p =
        restartFourPhaseCoordinateJointMap d
          (d.qStar,
            restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
    simpa only [p] using restartFourCurrentIntrinsicScalarPhaseJoint_base hd
  have hinv :=
    restartFourCurrentPhaseCoordinateInverse_joint_analyticAt_base hd
  have hc : AnalyticAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourCurrentPhaseCoordinateInverse hd qz.1
          (restartFourCurrentIntrinsicScalarPhaseJoint d qz).2) p := by
    change AnalyticAt ℝ
      ((fun qy : ℝ × RestartFourPhaseCoefficientState ↦
          restartFourCurrentPhaseCoordinateInverse hd qy.1 qy.2) ∘
        restartFourCurrentIntrinsicScalarPhaseJoint d) p
    exact hinv.comp_of_eq hphase hphaseBase
  change AnalyticAt ℝ
    (fun qz : RestartFourParameterState ↦
      (qz.1, restartFourCurrentPhaseCoordinateInverse hd qz.1
        (restartFourCurrentIntrinsicScalarPhaseJoint d qz).2)) p
  exact analyticAt_fst.prod hc

theorem restartFourCurrentIntrinsicScalarPhaseJoint_eventually_mem_target
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qz in nhds
        (d.qStar, restartFourLeadingEquilibrium d d.qStar),
      restartFourCurrentIntrinsicScalarPhaseJoint d qz ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).target := by
  have hbase : restartFourCurrentIntrinsicScalarPhaseJoint d
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).target := by
    rw [restartFourCurrentIntrinsicScalarPhaseJoint_base hd]
    exact restartFourPhaseCoordinateJointMap_base_mem_target hd
  exact
    (restartFourCurrentIntrinsicScalarPhaseJoint_analyticAt hd).continuousAt.eventually
      ((restartFourPhaseCoordinateJointHomeomorph hd).open_target.mem_nhds hbase)

end

end ProofProject
