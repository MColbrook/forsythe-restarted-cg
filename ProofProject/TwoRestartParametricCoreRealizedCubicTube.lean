module

public import ProofProject.TwoRestartParametricCoreStableColumn
public import ProofProject.TwoRestartParametricCoreCubicConclusion
public import ProofProject.TwoRestartPhysicalWeightedRemainders

@[expose] public section


/-!
# Uniform realized cubic core tube

This module combines the exact nearby tangent sheet, the stable distinguished
normal column, and the realized pure-normal Hessian into the physical cubic
core remainder used by the weighted division.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter Set

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "QCState" => (fun r : ℕ ↦ (TwoRestartParameterCoefficientState r))
local notation "QYState" => (fun r : ℕ ↦ (ℝ × TwoRestartPhaseFactorState r))

/-- Every sufficiently nearby tangent displacement lies on the exact physical
fixed sheet. -/
theorem twoRestartCurrentParametricCoreReturn_tangentFace_eventually
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ᶠ x in nhds (0 : CoreDisplacement r),
        x ⟨0, by have hr := configuration.source.restart_ge_four; omega⟩ = 0 →
          twoRestartCurrentParametricCoreReturn
            configuration.source configuration.phase_coprime qa x =
              twoRestartCurrentParametricCoreState
                configuration.source qa x := by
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
          (source.germ.recovery source.parameter))).det ≠ 0 := by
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
  have hphase : AnalyticAt ℝ phase pX := by
    have hraw : AnalyticAt ℝ
        ((fun qz : ℝ × State r ↦
          twoRestartCurrentScalarToRawPhase source qz.1 qz.2) ∘ state) pX :=
      (twoRestartCurrentScalarToRawPhase_joint_analyticAt_base source
        ).comp_of_eq hstate hstateZero
    exact (analyticAt_fst.comp hstate).prod hraw
  have hphaseZero : phase pX =
      twoRestartPhaseCoordinateJointMap source qcBase := by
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
  have etarget : ∀ᶠ qax in nhds pX, phase qax ∈ eChart.target := by
    apply hphaseTendsto.eventually
    apply eChart.open_target.mem_nhds
    exact eChart.map_source
      (twoRestartPhaseCoordinateJointBase_mem_source source hcoprime)
  have eopen : ∀ᶠ qax in nhds pX,
      TwoRestartPhaseTwoStepRegularData source
        (coeff qax).1 (coeff qax).2 :=
    hcoeffTendsto.eventually
      (twoRestartPhaseTwoStepRegularData_eventually_joint_base source
        configuration.P_eval_zero_ne configuration.Q_eval_zero_ne hdetP hdetQ)
  have hrootBase (i : Fin (r + 2)) :
      source.germ.coreRoot source.parameter i ≠
        source.germ.recovery source.parameter := by
    intro heq
    have hp := source.phaseP_pos i
    rw [scalarHopfPhaseWeightP, heq, sub_self, zero_mul, zero_div] at hp
    exact lt_irrefl 0 hp
  have erootNe : ∀ᶠ qax in nhds pX,
      ∀ i : Fin (r + 2), source.germ.coreRoot qax.1.1 i ≠ qax.1.2 := by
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
    have hne : source.germ.coreRoot pX.1.1 i - pX.1.2 ≠ 0 :=
      sub_ne_zero.mpr (hrootBase i)
    filter_upwards [hfun.continuousAt.eventually_ne hne] with qax hne'
    exact sub_ne_zero.mp hne'
  have efixed : ∀ᶠ qax in nhds pX,
      qax.2 ⟨0, by have hr := source.restart_ge_four; omega⟩ = 0 →
        twoRestartCurrentParametricCoreReturn
          source hcoprime qax.1 qax.2 =
            twoRestartCurrentParametricCoreState
              source qax.1 qax.2 := by
    filter_upwards [etarget, eopen, erootNe] with
      qax htarget hregular hrootNe
    intro hx
    let q := qax.1.1
    let a := qax.1.2
    let x := qax.2
    let z := twoRestartCurrentParametricCoreState source qax.1 x
    let y := twoRestartCurrentScalarToRawPhase source q z
    let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime q y
    have htarget' : (q, y) ∈ eChart.target := by
      simpa only [phase, state, q, x, z, y] using htarget
    have hregular' : TwoRestartPhaseTwoStepRegularData source q c := by
      simpa only [coeff, phase, state, q, x, z, y, c] using hregular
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
    have hzphi : scalarHopfStatePhi z = 0 := by
      simpa only [z, twoRestartCurrentParametricCoreState] using
        scalarHopfStatePhi_stateJoin source.restart_ge_two qax.1.2
          (x ⟨0, by have hr := source.restart_ge_four; omega⟩)
          (fun j ↦ source.germ.criticalB qax.1.1 j +
            x ⟨(j : ℕ) + 1,
              by have hr := source.restart_ge_four; omega⟩) 0
    have hreturn : twoRestartCurrentIntrinsicPhysicalReturn
        source hcoprime q z = z :=
      twoRestartCurrentIntrinsicPhysicalReturn_eq_of_regular_zeroNormal
        hcoprime hzphi htarget' hregular' hU hroot_ne
    simpa only [twoRestartCurrentParametricCoreReturn, q, x, z] using hreturn
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp efixed
  filter_upwards [hU] with qa hqa
  filter_upwards [hV] with x hx
  have hpair : (qa, x) ∈ U ×ˢ V := ⟨hqa, hx⟩
  exact hUV hpair

/-- On the same nearby tangent sheet, the exact core increment vanishes. -/
theorem twoRestartCurrentParametricCoreIncrement_tangentFace_eventually
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      ∀ᶠ x in nhds (0 : CoreDisplacement r),
        x ⟨0, by have hr := configuration.source.restart_ge_four; omega⟩ = 0 →
          twoRestartCurrentParametricCoreIncrement
            configuration.source configuration.phase_coprime qa x = 0 := by
  filter_upwards [
    twoRestartCurrentParametricCoreReturn_tangentFace_eventually configuration]
      with qa hqa
  filter_upwards [hqa] with x hx
  intro hzero
  unfold twoRestartCurrentParametricCoreIncrement
  rw [hx hzero]
  exact sub_self _

set_option maxHeartbeats 12000000 in
/-- Uniformly on a nearby moving recovery sheet, the physical core
remainder restricted to zero external mass is cubic in the core variables. -/
theorem twoRestartCurrentPhysicalRemainderCore_zeroExternal_isBigO_cubic_eventually
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      (fun x : CoreDisplacement r ↦
        twoRestartCurrentPhysicalRemainderCore configuration qa (x, 0))
        =O[nhds 0] (fun x : CoreDisplacement r ↦ ‖x‖ ^ 3) := by
  let regular := configuration.regular
  let source := configuration.regular.source
  let p : ℝ × ℝ :=
    (source.parameter, source.germ.recovery source.parameter)
  let f := fun qa : ℝ × ℝ ↦
    twoRestartCurrentParametricCoreIncrement
      source regular.phase_coprime qa
  have hbase : Tendsto
      (twoRestartQuadraticCoefficientBase source) (nhds p)
      (nhds (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)) := by
    simpa only [p, twoRestartQuadraticCoefficientBase_at_source] using
      (twoRestartQuadraticCoefficientBase_analyticAt source).continuousAt.tendsto
  have ejoint : ∀ᶠ qa in nhds p,
      AnalyticAt ℝ
        (twoRestartCurrentIntrinsicPhysicalJointReturn
          source regular.phase_coprime)
        (twoRestartQuadraticCoefficientBase source qa) :=
    hbase.eventually configuration.quadraticJet.jointReturn_analyticAt.eventually_analyticAt
  have efiber : ∀ᶠ qa in nhds p, AnalyticAt ℝ (f qa) 0 := by
    let joint := fun qax : (ℝ × ℝ) × CoreDisplacement r ↦ f qax.1 qax.2
    have hjoint : AnalyticAt ℝ joint (p, 0) := by
      simpa only [joint, f, source, regular, p] using
        twoRestartCurrentParametricCoreIncrement_joint_analyticAt
          configuration.regular
    have hinsert : Tendsto (fun qa : ℝ × ℝ ↦ (qa, (0 : CoreDisplacement r)))
        (nhds p) (nhds (p, 0)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [hinsert.eventually hjoint.eventually_analyticAt] with qa hqa
    have hzeroInsert : AnalyticAt ℝ
        (fun x : CoreDisplacement r ↦ (qa, x)) 0 :=
      analyticAt_const.prod analyticAt_id
    change AnalyticAt ℝ (joint ∘ fun x : CoreDisplacement r ↦ (qa, x)) 0
    exact hqa.comp hzeroInsert
  have efixed :=
    twoRestartCurrentParametricCoreIncrement_tangentFace_eventually
      configuration.regular
  have estable :=
    twoRestartCurrentParametricCoreNormalColumnStable_eventually
      configuration.regular
  have ecoeff := configuration.quadraticJet.eventually_coefficients_eq
  filter_upwards [efiber, efixed, estable, ejoint, ecoeff] with
      qa hfiber hface hstable hjoint hcoeff
  let i0 : Fin r := ⟨0, by have hr := source.restart_ge_four; omega⟩
  let e := twoRestartCurrentCoreNormalBasis source
  have hzero : f qa 0 = 0 := by
    exact hface.self_of_nhds rfl
  have htangent (t : CoreDisplacement r) (ht : t i0 = 0) :
      (fun s : ℝ ↦ f qa (s • t)) =ᶠ[nhds 0] fun _ ↦ 0 := by
    have hline : Tendsto (fun s : ℝ ↦ s • t) (nhds 0)
        (nhds (0 : CoreDisplacement r)) := by
      simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const t).continuousAt.tendsto
    filter_upwards [hline.eventually hface] with s hs
    exact hs (by simp [i0, ht])
  have hstable' : ∀ᶠ x in nhds (0 : CoreDisplacement r),
      x i0 = 0 → (fderiv ℝ (f qa) x) e = 0 := by
    simpa only [f, e, i0, source, regular] using hstable
  have hnormal : (fderiv ℝ (f qa) 0) e = 0 :=
    hstable'.self_of_nhds (by simp [i0])
  have hfirst : fderiv ℝ (f qa) 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    let t := x - x i0 • e
    have heval : e i0 = 1 := by
      simp [e, twoRestartCurrentCoreNormalBasis, i0]
    have ht0 : t i0 = 0 := by simp [t, heval]
    have hx : x = x i0 • e + t := by
      dsimp only [t]
      module
    have hline : HasDerivAt (fun s : ℝ ↦ s • t) t 0 := by
      simpa using (hasDerivAt_id (x := (0 : ℝ))).smul_const t
    have hcomp : HasDerivAt (fun s : ℝ ↦ f qa (s • t))
        ((fderiv ℝ (f qa) 0) t) 0 :=
      hfiber.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline (by simp)
    have hconst : HasDerivAt (fun s : ℝ ↦ f qa (s • t)) 0 0 :=
      (hasDerivAt_const (x := (0 : ℝ)) (0 : CoreDisplacement r)
        ).congr_of_eventuallyEq (htangent t ht0)
    have htderiv : (fderiv ℝ (f qa) 0) t = 0 := hcomp.unique hconst
    rw [hx, map_add, map_smul, hnormal, htderiv]
    simp
  have hcubic :=
    twoRestartCurrentParametricCoreIncrement_sub_stored_isBigO_cubic
      configuration qa hfiber hzero hfirst htangent hstable' hjoint hcoeff
  simpa only [f, source, regular,
    TwoRestartRealizedRegularHopfConfiguration.source,
    twoRestartCurrentPhysicalRemainderCore_zeroExternal] using hcubic

end

end ProofProject
