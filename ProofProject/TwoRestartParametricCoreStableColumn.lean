module

public import ProofProject.TwoRestartParametricCoreCubic
public import ProofProject.TwoRestartPhaseTwoStepRegularJointCollar

@[expose] public section


/-!
# Stable distinguished column on the moving core sheet

This transports the arbitrary-phase physical normal-column calculation
through the joint nonlinear chart, uniformly 
parameter and in tangent displacements of the fixed sheet.
-/

namespace ProofProject

noncomputable section

open Filter Set

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "QCState" => (fun r : ℕ ↦ (TwoRestartParameterCoefficientState r))
local notation "QYState" => (fun r : ℕ ↦ (ℝ × TwoRestartPhaseFactorState r))

/-- An analytic right inverse of the joint nonlinear chart supplies every
fixed-parameter phase tangent. -/
private theorem twoRestartPhaseCoordinateMap_fderiv_surjective_of_inverse
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    {q : ℝ} {y t : TwoRestartPhaseFactorState r}
    (hy : (q, y) ∈
      (twoRestartPhaseCoordinateJointHomeomorph source hcoprime).target)
    (hinverse : AnalyticAt ℝ
      (fun qy : QYState r ↦
        twoRestartCurrentPhaseCoordinateInverse
          source hcoprime qy.1 qy.2) (q, y))
    (hregular : TwoRestartPhaseTwoStepRegularData source q
      (twoRestartCurrentPhaseCoordinateInverse source hcoprime q y)) :
    ∃ v : TwoRestartPhaseCoefficientState r,
      (fderiv ℝ (twoRestartPhaseCoordinateMap source q)
        (twoRestartCurrentPhaseCoordinateInverse source hcoprime q y)) v = t := by
  let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q y
  let phi := twoRestartPhaseCoordinateMap source q
  let psi : TwoRestartPhaseFactorState r →
      TwoRestartPhaseCoefficientState r := fun z ↦
    twoRestartCurrentPhaseCoordinateInverse source hcoprime q z
  let phaseLine : ℝ → TwoRestartPhaseFactorState r := fun s ↦ y + s • t
  let coeffLine : ℝ → TwoRestartPhaseCoefficientState r := fun s ↦
    psi (phaseLine s)
  let v := (fderiv ℝ psi y) t
  have hpsi : AnalyticAt ℝ psi y := by
    let insert : TwoRestartPhaseFactorState r → QYState r := fun z ↦ (q, z)
    have hinsert : AnalyticAt ℝ insert y := analyticAt_const.prod analyticAt_id
    change AnalyticAt ℝ
      ((fun qy : QYState r ↦
        twoRestartCurrentPhaseCoordinateInverse
          source hcoprime qy.1 qy.2) ∘ insert) y
    exact hinverse.comp hinsert
  have hphaseLine : HasDerivAt phaseLine t 0 := by
    simpa [phaseLine] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const t).const_add y
  have hphaseLineZero : phaseLine 0 = y := by simp [phaseLine]
  have hcoeffLine : HasDerivAt coeffLine v 0 := by
    change HasDerivAt (psi ∘ phaseLine) v 0
    simpa only [v] using
      hpsi.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hphaseLine hphaseLineZero.symm
  have hcoeffLineZero : coeffLine 0 = c := by
    simp [coeffLine, phaseLine, psi, c]
  have hphi : AnalyticAt ℝ phi c := by
    simpa only [phi, c] using
      twoRestartPhaseCoordinateMap_analyticAt_of_regular source
        hregular.parameter_mem _ hregular.incoming_eval_ne
          hregular.partner_raw_det_ne
  have hcomposed : HasDerivAt (phi ∘ coeffLine)
      ((fderiv ℝ phi c) v) 0 :=
    hphi.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcoeffLine hcoeffLineZero.symm
  have hjointLine : Tendsto (fun s ↦ (q, phaseLine s)) (nhds 0)
      (nhds (q, y)) := by
    have hconst : ContinuousAt (fun _ : ℝ ↦ q) 0 := continuousAt_const
    have htend := (hconst.prodMk hphaseLine.continuousAt).tendsto
    simpa only [hphaseLineZero] using htend
  have etarget : ∀ᶠ s in nhds (0 : ℝ),
      (q, phaseLine s) ∈
        (twoRestartPhaseCoordinateJointHomeomorph source hcoprime).target :=
    hjointLine.eventually
      ((twoRestartPhaseCoordinateJointHomeomorph source hcoprime
        ).open_target.mem_nhds hy)
  have eright : (phi ∘ coeffLine) =ᶠ[nhds 0] phaseLine := by
    filter_upwards [etarget] with s hs
    simpa only [Function.comp_apply, phi, coeffLine, psi] using
      twoRestartCurrentPhaseCoordinateInverse_right_inv
        source hcoprime hs
  have hrightDeriv : HasDerivAt (phi ∘ coeffLine) t 0 :=
    hphaseLine.congr_of_eventuallyEq eright
  refine ⟨v, ?_⟩
  simpa only [phi, c] using hcomposed.unique hrightDeriv

/-- The normal projection forgets recovery-root shear and sends the unit
physical normal direction to the distinguished core basis. -/
private theorem twoRestartNormalVectorCLM_stateJoin_root_one
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) (k : ℝ) :
    twoRestartNormalVectorCLM source
        (scalarHopfStateJoin source.restart_ge_two k 1 0 0) =
      twoRestartCurrentCoreNormalBasis source := by
  funext j
  let i0 : Fin r := ⟨0, by have hr := source.restart_ge_four; omega⟩
  by_cases hj : j = i0
  · subst j
    change Fin.append ![1] (0 : Fin (r - 1) → ℝ) 0 =
      (Pi.single i0 (1 : ℝ) : Fin r → ℝ) i0
    rw [Pi.single_eq_same]
    rfl
  · have hjval : j.1 ≠ 0 := by
      intro hzero
      apply hj
      apply Fin.ext
      simpa [i0] using hzero
    let b : Fin (r - 1) := ⟨j.1 - 1, by
      have hr := source.restart_ge_four
      omega⟩
    have hjB : j = twoRestartNormalBIndex source.restart_ge_two b := by
      apply Fin.ext
      simp [twoRestartNormalBIndex, b]
      omega
    rw [hjB, twoRestartNormalVectorCLM_apply,
      twoRestartNormalVector_succ]
    have hne : i0 ≠ twoRestartNormalBIndex source.restart_ge_two b := by
      intro heq
      have hv := congrArg Fin.val heq
      simp [i0, twoRestartNormalBIndex, b] at hv
    unfold scalarHopfStateB scalarHopfStateJoin
      twoRestartCurrentCoreNormalBasis
    simp only [Function.comp_apply]
    rw [show Fin.cast (by omega : r + 3 = 2 + ((r - 1) + 2))
        (⟨(b : ℕ) + 2, by omega⟩ : Fin (r + 3)) =
          Fin.natAdd 2 (Fin.castAdd 2 b) by
      apply Fin.ext
      simp
      omega]
    change Fin.append ![k, 1] (Fin.append (0 : Fin (r - 1) → ℝ) 0)
        (Fin.natAdd 2 (Fin.castAdd 2 b)) =
      (Pi.single i0 (1 : ℝ) : Fin r → ℝ)
        (twoRestartNormalBIndex source.restart_ge_two b)
    rw [Fin.append_right, Fin.append_left]
    simp only [Pi.zero_apply]
    simp [hne.symm]

/-- A physical pure-normal return column whose only extra component is the
recovery-root shear gives zero distinguished column after normal projection
and subtraction of the identity. -/
private theorem twoRestartCurrentParametricCoreIncrement_fderiv_normal_eq_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter))
    (qa : ℝ × ℝ) (x : CoreDisplacement r) (k : ℝ)
    (hreturnDiff : DifferentiableAt ℝ
      (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime qa.1)
      (twoRestartCurrentParametricCoreState source qa x))
    (hcolumn :
      (fderiv ℝ
        (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime qa.1)
        (twoRestartCurrentParametricCoreState source qa x))
          (scalarHopfStateJoin source.restart_ge_two 0 1 0 0) =
        scalarHopfStateJoin source.restart_ge_two k 1 0 0)
    (hincrementDiff : DifferentiableAt ℝ
      (twoRestartCurrentParametricCoreIncrement source hcoprime qa) x) :
    (fderiv ℝ (twoRestartCurrentParametricCoreIncrement source hcoprime qa) x)
        (twoRestartCurrentCoreNormalBasis source) = 0 := by
  let e := twoRestartCurrentCoreNormalBasis source
  let normal : State r := scalarHopfStateJoin source.restart_ge_two 0 1 0 0
  let returned : State r := scalarHopfStateJoin source.restart_ge_two k 1 0 0
  let line : ℝ → CoreDisplacement r := fun s ↦ x + s • e
  let stateLine : ℝ → State r := fun s ↦
    twoRestartCurrentParametricCoreState source qa (line s)
  let i0 : Fin r := ⟨0, by have hr := source.restart_ge_four; omega⟩
  let iB : Fin (r - 1) → Fin r := fun j ↦
    ⟨(j : ℕ) + 1, by have hr := source.restart_ge_four; omega⟩
  have hline : HasDerivAt line e 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const e).const_add x
  have hlineZero : line 0 = x := by simp [line]
  let blocks : ℝ → ((ℝ × ℝ) × ((Fin (r - 1) → ℝ) × (Fin 2 → ℝ))) := fun s ↦
    ((qa.2, (line s) i0),
      ((fun j ↦ source.germ.criticalB qa.1 j +
        (line s) (iB j)), 0))
  have he0 : e i0 = 1 := by
    change (Pi.single i0 (1 : ℝ) : Fin r → ℝ) i0 = 1
    rw [Pi.single_eq_same]
  have heB (j : Fin (r - 1)) :
      e (iB j) = 0 := by
    change (Pi.single i0 (1 : ℝ) : Fin r → ℝ) (iB j) = 0
    rw [Pi.single_eq_of_ne]
    intro heq
    have hv := congrArg Fin.val heq
    simp [i0, iB] at hv
  have hA : HasDerivAt (fun _ : ℝ ↦ qa.2) 0 0 := hasDerivAt_const 0 qa.2
  have hU : HasDerivAt
      (fun s ↦ (line s) i0) 1 0 := by
    have h := hasDerivAt_pi.1 hline i0
    exact h.congr_deriv he0
  have hB : HasDerivAt (fun s ↦ fun j : Fin (r - 1) ↦
      source.germ.criticalB qa.1 j +
        (line s) (iB j)) 0 0 := by
    apply hasDerivAt_pi.2
    intro j
    have h := (hasDerivAt_pi.1 hline (iB j)).const_add
        (source.germ.criticalB qa.1 j)
    exact h.congr_deriv (heB j)
  have hExternal : HasDerivAt (fun _ : ℝ ↦ (0 : Fin 2 → ℝ)) 0 0 :=
    hasDerivAt_const 0 _
  have hblocks : HasDerivAt blocks ((0, 1), (0, 0)) 0 := by
    simpa only [blocks] using (hA.prodMk hU).prodMk (hB.prodMk hExternal)
  have hstateLine : HasDerivAt stateLine normal 0 := by
    change HasDerivAt
      ((scalarHopfStateJoinCLM source.restart_ge_two) ∘ blocks) normal 0
    have h := (scalarHopfStateJoinCLM source.restart_ge_two).hasFDerivAt
      |>.comp_hasDerivAt 0 hblocks
    simpa [normal, scalarHopfStateJoinCLM_apply] using h
  have hstateLineZero : stateLine 0 =
      twoRestartCurrentParametricCoreState source qa x := by
    simp [stateLine, line]
  have hreturnLine : HasDerivAt
      (fun s ↦ twoRestartCurrentIntrinsicPhysicalReturn source hcoprime
        qa.1 (stateLine s)) returned 0 := by
    have h := hreturnDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hstateLine hstateLineZero.symm
    exact h.congr_deriv (by simpa only [normal, returned] using hcolumn)
  have hnormalProj : twoRestartNormalVectorCLM source normal = e := by
    simpa only [normal, e] using
      twoRestartNormalVectorCLM_stateJoin_root_one source 0
  have hreturnedProj : twoRestartNormalVectorCLM source returned = e := by
    simpa only [returned, e] using
      twoRestartNormalVectorCLM_stateJoin_root_one source k
  have hselectedReturn : HasDerivAt
      (fun s ↦ twoRestartNormalVectorCLM source
        (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime
          qa.1 (stateLine s))) e 0 := by
    have h := (twoRestartNormalVectorCLM source).hasFDerivAt
      |>.comp_hasDerivAt 0 hreturnLine
    exact h.congr_deriv hreturnedProj
  have hselectedState : HasDerivAt
      (fun s ↦ twoRestartNormalVectorCLM source (stateLine s)) e 0 :=
    ((twoRestartNormalVectorCLM source).hasFDerivAt.comp_hasDerivAt
      0 hstateLine).congr_deriv hnormalProj
  have hzeroLine : HasDerivAt
      (fun s ↦ twoRestartCurrentParametricCoreIncrement source hcoprime
        qa (line s)) 0 0 := by
    change HasDerivAt (fun s ↦
      twoRestartNormalVectorCLM source
          (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime
            qa.1 (stateLine s)) -
        twoRestartNormalVectorCLM source (stateLine s)) 0 0
    have hsub := (hselectedReturn.sub hselectedState).congr_deriv (sub_self e)
    apply hsub.congr_of_eventuallyEq
    filter_upwards [] with s
    rfl
  have hchain : HasDerivAt
      (fun s ↦ twoRestartCurrentParametricCoreIncrement source hcoprime
        qa (line s))
      ((fderiv ℝ
        (twoRestartCurrentParametricCoreIncrement source hcoprime qa) x) e) 0 :=
    hincrementDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
  simpa only [e] using hchain.unique hzeroLine

set_option maxHeartbeats 12000000 in
/-- The exact physical normal column and its projected core cancellation
hold simultaneously at every nearby tangent-sheet point. -/
theorem twoRestartCurrentPhysicalNormalColumnAndCoreStable_eventually
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ᶠ x in nhds (0 : CoreDisplacement r),
        x ⟨0, by have hr := configuration.source.restart_ge_four; omega⟩ = 0 →
          let z := twoRestartCurrentParametricCoreState
            configuration.source qa x
          let y := twoRestartCurrentScalarToRawPhase
            configuration.source qa.1 z
          let c := twoRestartCurrentPhaseCoordinateInverse
            configuration.source configuration.phase_coprime qa.1 y
          (twoRestartPhaseCoordinateMap configuration.source qa.1 c = y) ∧
          DifferentiableAt ℝ
            (twoRestartCurrentIntrinsicPhysicalReturn
              configuration.source configuration.phase_coprime qa.1) z ∧
          ((fderiv ℝ
            (twoRestartCurrentIntrinsicPhysicalReturn
              configuration.source configuration.phase_coprime qa.1) z)
              (scalarHopfStateJoin configuration.source.restart_ge_two 0 1 0 0) =
                scalarHopfStateJoin configuration.source.restart_ge_two
                  (2 * (scalarHopfDelta configuration.source.germ.coreRoot qa.1).eval c.1 /
                    twoRestartGeneralFactorC configuration.source qa.1 c)
                  1 0 0) ∧
          (fderiv ℝ
            (twoRestartCurrentParametricCoreIncrement
              configuration.source configuration.phase_coprime qa) x)
              (twoRestartCurrentCoreNormalBasis configuration.source) = 0 := by
  let source := configuration.source
  let hcoprime := configuration.phase_coprime
  let pQA : ℝ × ℝ :=
    (source.parameter, source.germ.recovery source.parameter)
  let pX : (ℝ × ℝ) × CoreDisplacement r := (pQA, 0)
  let state : ((ℝ × ℝ) × CoreDisplacement r) → ℝ × State r := fun qax ↦
    (qax.1.1, twoRestartCurrentParametricCoreState source qax.1 qax.2)
  let phase : ((ℝ × ℝ) × CoreDisplacement r) → QYState r := fun qax ↦
    ((state qax).1,
      twoRestartCurrentScalarToRawPhase source
        (state qax).1 (state qax).2)
  let coeff : ((ℝ × ℝ) × CoreDisplacement r) → QCState r := fun qax ↦
    ((phase qax).1,
      twoRestartCurrentPhaseCoordinateInverse source hcoprime
        (phase qax).1 (phase qax).2)
  let eChart := twoRestartPhaseCoordinateJointHomeomorph source hcoprime
  let cBase := twoRestartPhaseCoefficientBase source source.parameter
    (source.germ.recovery source.parameter)
  let qcBase : QCState r := (source.parameter, cBase)
  have hdetP :
      (finiteMomentGram r (source.germ.coreRoot source.parameter)
        (scalarHopfPhaseWeightP source.Q source.germ.coreRoot source.parameter
          (source.germ.recovery source.parameter))).det ≠ 0 :=
    by
      simpa only [twoRestartPhasePWeight,
        twoRestartPhaseCoefficientChartToWeight_base
          source source.parameter_mem (source.germ.recovery source.parameter)] using
        twoRestartPhaseCoefficientChartToWeight_base_det_ne_zero source
  have hdetQ :
      (finiteMomentGram r (source.germ.coreRoot source.parameter)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot source.parameter
          (source.germ.recovery source.parameter))).det ≠ 0 :=
    twoRestartPhasePartner_base_det_ne_zero source
  have hstate : AnalyticAt ℝ state pX := by
    simpa only [state, source, pX, pQA] using
      twoRestartCurrentParametricCoreJointState_analyticAt configuration
  have hstateZero : state pX =
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
    simpa only [state, source, pX, pQA] using
      twoRestartCurrentParametricCoreJointState_base configuration
  have hstateTendsto : Tendsto state (nhds pX)
      (nhds (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)) := by
    simpa only [hstateZero] using hstate.continuousAt.tendsto
  have hphase : AnalyticAt ℝ phase pX := by
    have hraw : AnalyticAt ℝ
        ((fun qz : ℝ × State r ↦
          twoRestartCurrentScalarToRawPhase source qz.1 qz.2) ∘ state) pX :=
      (twoRestartCurrentScalarToRawPhase_joint_analyticAt_base source
        ).comp_of_eq hstate hstateZero
    exact (analyticAt_fst.comp hstate).prod hraw
  have hphaseZero : phase pX = twoRestartPhaseCoordinateJointMap source qcBase := by
    apply Prod.ext
    · change (state pX).1 = source.parameter
      rw [hstateZero]
    · change twoRestartCurrentScalarToRawPhase source
          (state pX).1 (state pX).2 =
        twoRestartPhaseCoordinateMap source source.parameter cBase
      rw [hstateZero, twoRestartCurrentScalarToRawPhase_equilibrium]
      exact (twoRestartPhaseCoordinateMap_base source
        source.parameter_mem (source.germ.recovery source.parameter) hdetQ).symm
  have hphaseTendsto : Tendsto phase (nhds pX)
      (nhds (twoRestartPhaseCoordinateJointMap source qcBase)) := by
    simpa only [hphaseZero] using hphase.continuousAt.tendsto
  have hcoeff : AnalyticAt ℝ coeff pX := by
    have hinv : AnalyticAt ℝ
        ((fun qy : QYState r ↦
          twoRestartCurrentPhaseCoordinateInverse source hcoprime
            qy.1 qy.2) ∘ phase) pX :=
      (twoRestartCurrentPhaseCoordinateInverse_joint_analyticAt_base
        source hcoprime).comp_of_eq hphase hphaseZero
    exact (analyticAt_fst.comp hphase).prod hinv
  have hcoeffZero : coeff pX = qcBase := by
    apply Prod.ext
    · change (phase pX).1 = qcBase.1
      rw [hphaseZero]
      rfl
    · change twoRestartCurrentPhaseCoordinateInverse source hcoprime
          (phase pX).1 (phase pX).2 = cBase
      rw [hphaseZero]
      exact twoRestartCurrentPhaseCoordinateInverse_apply_map_base
        source hcoprime
  have hcoeffTendsto : Tendsto coeff (nhds pX) (nhds qcBase) := by
    simpa only [hcoeffZero] using hcoeff.continuousAt.tendsto
  have hqaTendsto : Tendsto
      (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.1)
      (nhds pX) (nhds pQA) := continuousAt_fst
  have etarget : ∀ᶠ qax in nhds pX, phase qax ∈ eChart.target := by
    apply hphaseTendsto.eventually
    apply eChart.open_target.mem_nhds
    exact eChart.map_source
      (twoRestartPhaseCoordinateJointBase_mem_source source hcoprime)
  have esource : ∀ᶠ qax in nhds pX, coeff qax ∈ eChart.source :=
    hcoeffTendsto.eventually
      (eChart.open_source.mem_nhds
        (twoRestartPhaseCoordinateJointBase_mem_source source hcoprime))
  have eopen : ∀ᶠ qax in nhds pX,
      ∀ᶠ qc in nhds (coeff qax),
        TwoRestartPhaseTwoStepRegularData source qc.1 qc.2 :=
    hcoeffTendsto.eventually
      ((twoRestartPhaseTwoStepRegularData_eventually_joint_base source
        configuration.P_eval_zero_ne configuration.Q_eval_zero_ne hdetP hdetQ
        ).eventually_nhds)
  have einverse : ∀ᶠ qax in nhds pX,
      AnalyticAt ℝ
        (fun qy : QYState r ↦
          twoRestartCurrentPhaseCoordinateInverse source hcoprime
            qy.1 qy.2) (phase qax) :=
    hphaseTendsto.eventually
      ((twoRestartCurrentPhaseCoordinateInverse_joint_analyticAt_base
        source hcoprime).eventually_analyticAt)
  have ereturnDiff : ∀ᶠ qax in nhds pX,
      DifferentiableAt ℝ
        (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime
          (state qax).1) (state qax).2 := by
    have ejoint : ∀ᶠ qz in nhds
        (source.parameter,
          source.germ.equilibrium source.restart_ge_two source.parameter),
        AnalyticAt ℝ
          (twoRestartCurrentIntrinsicPhysicalJointReturn source hcoprime)
          qz :=
      (twoRestartCurrentIntrinsicPhysicalJointReturn_analyticAt_base
        configuration).eventually_analyticAt
    filter_upwards [hstateTendsto.eventually ejoint] with qax hqax
    let insert : State r → ℝ × State r := fun z ↦ ((state qax).1, z)
    have hins : AnalyticAt ℝ insert (state qax).2 :=
      analyticAt_const.prod analyticAt_id
    change DifferentiableAt ℝ
      ((twoRestartCurrentIntrinsicPhysicalJointReturn source hcoprime) ∘
        insert) (state qax).2
    exact (hqax.comp (f := insert) hins).differentiableAt
  have eincrementDiff : ∀ᶠ qax in nhds pX,
      DifferentiableAt ℝ
        (twoRestartCurrentParametricCoreIncrement source hcoprime qax.1)
        qax.2 := by
    filter_upwards [
      (twoRestartCurrentParametricCoreIncrement_joint_analyticAt
        configuration).eventually_analyticAt] with qax hqax
    have hins : AnalyticAt ℝ
        (fun x : CoreDisplacement r ↦ (qax.1, x)) qax.2 :=
      analyticAt_const.prod analyticAt_id
    exact (hqax.comp hins).differentiableAt
  have hrootBase (i : Fin (r + 2)) :
      source.germ.coreRoot source.parameter i ≠
        source.germ.recovery source.parameter := by
    intro heq
    have hp := source.phaseP_pos i
    rw [scalarHopfPhaseWeightP, heq, sub_self, zero_mul, zero_div] at hp
    exact lt_irrefl 0 hp
  have erootNe : ∀ᶠ qax in nhds pX,
      ∀ i : Fin (r + 2),
        source.germ.coreRoot qax.1.1 i ≠ qax.1.2 := by
    rw [eventually_all]
    intro i
    have hfun : AnalyticAt ℝ
        (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
          source.germ.coreRoot qax.1.1 i - qax.1.2) pX := by
      have hq : AnalyticAt ℝ
          (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.1.1) pX :=
        analyticAt_fst.comp analyticAt_fst
      have hr : AnalyticAt ℝ
          (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦
            source.germ.coreRoot qax.1.1 i) pX := by
        change AnalyticAt ℝ
          ((fun q ↦ source.germ.coreRoot q i) ∘
            fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.1.1) pX
        exact (source.coreRoot_analyticAt i).comp
          (f := fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.1.1) hq
      have ha : AnalyticAt ℝ
          (fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ qax.1.2) pX := by
        change AnalyticAt ℝ (Prod.snd ∘ Prod.fst) pX
        exact analyticAt_snd.comp analyticAt_fst
      exact hr.sub ha
    have hne : source.germ.coreRoot pX.1.1 i - pX.1.2 ≠ 0 := by
      exact sub_ne_zero.mpr (hrootBase i)
    filter_upwards [hfun.continuousAt.eventually_ne hne] with qax hne'
    exact sub_ne_zero.mp hne'
  have ecolumn : ∀ᶠ qax in nhds pX,
      qax.2 ⟨0, by have hr := source.restart_ge_four; omega⟩ = 0 →
        let z := twoRestartCurrentParametricCoreState source qax.1 qax.2
        let y := twoRestartCurrentScalarToRawPhase source qax.1.1 z
        let c := twoRestartCurrentPhaseCoordinateInverse
          source hcoprime qax.1.1 y
        (twoRestartPhaseCoordinateMap source qax.1.1 c = y) ∧
        DifferentiableAt ℝ
          (twoRestartCurrentIntrinsicPhysicalReturn
            source hcoprime qax.1.1) z ∧
        ((fderiv ℝ
          (twoRestartCurrentIntrinsicPhysicalReturn
            source hcoprime qax.1.1) z)
            (scalarHopfStateJoin source.restart_ge_two 0 1 0 0) =
              scalarHopfStateJoin source.restart_ge_two
                (2 * (scalarHopfDelta source.germ.coreRoot qax.1.1).eval c.1 /
                  twoRestartGeneralFactorC source qax.1.1 c)
                1 0 0) ∧
        (fderiv ℝ
          (twoRestartCurrentParametricCoreIncrement source hcoprime qax.1)
          qax.2) (twoRestartCurrentCoreNormalBasis source) = 0 := by
    filter_upwards [etarget, esource, eopen, einverse, ereturnDiff,
      eincrementDiff, erootNe] with qax htarget hsource hopen hinverse
        hreturnDiff hincrementDiff hrootNe
    intro hx
    let q := qax.1.1
    let a := qax.1.2
    let x := qax.2
    let z := twoRestartCurrentParametricCoreState source qax.1 x
    let y := twoRestartCurrentScalarToRawPhase source q z
    let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q y
    have htarget' : (q, y) ∈ eChart.target := by
      simpa only [phase, state, q, x, z, y] using htarget
    have hsource' : (q, c) ∈ eChart.source := by
      simpa only [coeff, phase, state, q, x, z, y, c] using hsource
    have hopen' : ∀ᶠ qc in nhds (q, c),
        TwoRestartPhaseTwoStepRegularData source qc.1 qc.2 := by
      simpa only [coeff, phase, state, q, x, z, y, c] using hopen
    have hinverse' : AnalyticAt ℝ
        (fun qy : QYState r ↦
          twoRestartCurrentPhaseCoordinateInverse source hcoprime
            qy.1 qy.2) (q, y) := by
      simpa only [phase, state, q, x, z, y] using hinverse
    have hright : twoRestartPhaseCoordinateMap source q c = y := by
      simpa only [c] using
        twoRestartCurrentPhaseCoordinateInverse_right_inv
          source hcoprime htarget'
    have hcroot : c.1 = a := by
      have ht := congrArg Prod.fst hright
      simpa [y, z, q, a, twoRestartCurrentScalarToRawPhase,
        twoRestartCurrentParametricCoreState,
        twoRestartPhaseCoordinateMap] using ht
    have hU : twoRestartPhaseFactorU
        (scalarHopfDelta source.germ.coreRoot q) c.1
        (generalMonicPolynomial r c.2)
        (twoRestartPhasePartnerPolynomial source q c.1
          (generalMonicPolynomial r c.2)) = 0 := by
      have ht := congrArg (fun w : TwoRestartPhaseFactorState r ↦
        w.2 (twoRestartNormalUIndex source.restart_ge_two)) hright
      have hyU : y.2 (twoRestartNormalUIndex source.restart_ge_two) =
          x ⟨0, by have hr := source.restart_ge_four; omega⟩ := by
        simp only [y, twoRestartCurrentScalarToRawPhase]
        rw [twoRestartNormalVector_zero,
          twoRestartNormalVector_zero]
        simp [z, twoRestartCurrentParametricCoreState,
          twoRestartPhaseIntrinsicBase,
          twoRestartNormalUIndex, ScalarHopfLeadingGerm.equilibrium]
      have ht' := ht.trans (hyU.trans (by simpa only [x] using hx))
      simpa [twoRestartPhaseCoordinateMap,
        twoRestartPhaseFactorCoordinates,
        twoRestartPhaseIncomingPolynomial,
        twoRestartPhaseCoefficientPartner,
        twoRestartNormalUIndex] using ht'
    have hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠ c.1 := by
      intro i
      rw [hcroot]
      simpa only [q, a] using hrootNe i
    have hregular : TwoRestartPhaseTwoStepRegularData source q c :=
      hopen'.self_of_nhds
    have hopenFixed : ∀ᶠ c' in nhds c,
        TwoRestartPhaseTwoStepRegularData source q c' := by
      have hins : Tendsto (fun c' ↦ (q, c')) (nhds c) (nhds (q, c)) :=
        (continuousAt_const.prodMk continuousAt_id).tendsto
      exact hins.eventually hopen'
    have hsourceFixed : ∀ᶠ c' in nhds c, (q, c') ∈ eChart.source := by
      have hins : Tendsto (fun c' ↦ (q, c')) (nhds c) (nhds (q, c)) :=
        (continuousAt_const.prodMk continuousAt_id).tendsto
      exact hins.eventually (eChart.open_source.mem_nhds hsource')
    obtain ⟨v, hv⟩ :=
      twoRestartPhaseCoordinateMap_fderiv_surjective_of_inverse
        hcoprime htarget' hinverse' hregular
          (t := twoRestartPureNormalFactorDirection 1)
    have hzphi : scalarHopfStatePhi z = 0 := by
      simpa only [z, twoRestartCurrentParametricCoreState] using
        scalarHopfStatePhi_stateJoin source.restart_ge_two qax.1.2
          (x ⟨0, by have hr := source.restart_ge_four; omega⟩)
          (fun j ↦ source.germ.criticalB qax.1.1 j +
            x ⟨(j : ℕ) + 1, by have hr := source.restart_ge_four; omega⟩) 0
    have hreconstruct : twoRestartCurrentRawPhaseToScalar source q
        (twoRestartPhaseCoordinateMap source q c) 0 = z := by
      rw [hright]
      rw [← hzphi]
      exact twoRestartCurrentRawPhaseToScalar_scalarToRawPhase source q z
    have hreturnDiff' : DifferentiableAt ℝ
        (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime q)
        (twoRestartCurrentRawPhaseToScalar source q
          (twoRestartPhaseCoordinateMap source q c) 0) := by
      rw [hreconstruct]
      simpa only [state, q, x, z] using hreturnDiff
    have hcolumn := twoRestartCurrentIntrinsicPhysicalReturn_fderiv_pureNormal
      hcoprime hopenFixed hsourceFixed hU hroot_ne hv hreturnDiff'
    dsimp only at hcolumn
    rw [hreconstruct] at hcolumn
    have hcolumn' :
        (fderiv ℝ
          (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime q) z)
            (scalarHopfStateJoin source.restart_ge_two 0 1 0 0) =
          scalarHopfStateJoin source.restart_ge_two
            (2 * (scalarHopfDelta source.germ.coreRoot q).eval c.1 /
              twoRestartGeneralFactorC source q c) 1 0 0 := by
      simpa [mul_one] using hcolumn
    refine ⟨hright, (by simpa only [state, q, x, z] using hreturnDiff),
      hcolumn', ?_⟩
    exact twoRestartCurrentParametricCoreIncrement_fderiv_normal_eq_zero
      source hcoprime qax.1 x
        (2 * (scalarHopfDelta source.germ.coreRoot q).eval c.1 /
          twoRestartGeneralFactorC source q c)
      (by simpa only [state, q, x, z] using hreturnDiff)
      hcolumn'
      (by simpa only [x] using hincrementDiff)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp ecolumn
  filter_upwards [hU] with qa hqa
  filter_upwards [hV] with x hx
  have hpair : (qa, x) ∈ U ×ˢ V := ⟨hqa, hx⟩
  exact hUV hpair

/-- The distinguished normal column of the moving core increment vanishes
at every nearby tangent-sheet point. -/
theorem twoRestartCurrentParametricCoreNormalColumnStable_eventually
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ᶠ x in nhds (0 : CoreDisplacement r),
        x ⟨0, by have hr := configuration.source.restart_ge_four; omega⟩ = 0 →
          (fderiv ℝ
            (twoRestartCurrentParametricCoreIncrement
              configuration.source configuration.phase_coprime qa) x)
              (twoRestartCurrentCoreNormalBasis configuration.source) = 0 := by
  filter_upwards [
    twoRestartCurrentPhysicalNormalColumnAndCoreStable_eventually configuration]
      with qa hqa
  filter_upwards [hqa] with x hx
  intro hzero
  exact (hx hzero).2.2.2

end

end ProofProject
