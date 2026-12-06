module

public import ProofProject.TwoRestartParametricCoreRealizedCubicTube
public import ProofProject.TwoRestartPhysicalWeightedAnalyticity

@[expose] public section


/-!
# Recovery-coordinate physical first jet

This module combines the exact tangent fixed sheet with the exact physical
pure-normal column.  It proves that the recovery-coordinate physical defect
has no constant term and no weight-one core derivative on one moving
parameter collar.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "WeightedDisplacement" =>
  (fun r : ℕ ↦ (CoreDisplacement r × (Fin 2 → ℝ)))

/-- On a nearby moving fixed sheet, the current return is
differentiable and has the exact recovery-shear/pure-normal column retained
by the source normalization. -/
theorem twoRestartCurrentPhysicalReturn_normalColumn_fixedSheet_eventually
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      DifferentiableAt ℝ
          (twoRestartCurrentIntrinsicPhysicalReturn
            configuration.source configuration.phase_coprime qa.1)
          (twoRestartCurrentFixedSheetState
            configuration.source qa.1 qa.2) ∧
        (fderiv ℝ
          (twoRestartCurrentIntrinsicPhysicalReturn
            configuration.source configuration.phase_coprime qa.1)
          (twoRestartCurrentFixedSheetState
            configuration.source qa.1 qa.2))
            (scalarHopfStateJoin configuration.source.restart_ge_two 0 1 0 0) =
          scalarHopfStateJoin configuration.source.restart_ge_two
            (2 * (scalarHopfDelta configuration.source.germ.coreRoot qa.1).eval qa.2 /
              configuration.source.C0) 1 0 0 := by
  let source := configuration.source
  let hcoprime := configuration.phase_coprime
  filter_upwards [
    twoRestartCurrentPhysicalNormalColumnAndCoreStable_eventually configuration]
      with qa hqa
  have h := hqa.self_of_nhds (by simp)
  dsimp only at h
  let c := twoRestartCurrentPhaseCoordinateInverse source hcoprime qa.1
    (twoRestartCurrentScalarToRawPhase source qa.1
      (twoRestartCurrentParametricCoreState source qa 0))
  have hmap : twoRestartPhaseCoordinateMap source qa.1 c =
      twoRestartPhaseIntrinsicBase source qa.1 qa.2 := by
    simpa only [c, twoRestartCurrentParametricCoreState_zero,
      twoRestartCurrentScalarToRawPhase_fixedSheet] using h.1
  have hcroot : c.1 = qa.2 := by
    have ht := congrArg Prod.fst hmap
    simpa [twoRestartPhaseCoordinateMap,
      twoRestartPhaseIntrinsicBase] using ht
  have hC : twoRestartGeneralFactorC source qa.1 c = source.C0 := by
    have ht := congrFun (congrArg Prod.snd hmap)
      (⟨1, by have hr := source.restart_ge_four; omega⟩ : Fin r)
    simpa [twoRestartGeneralFactorC,
      twoRestartPhaseCoordinateMap,
      twoRestartPhaseIncomingPolynomial,
      twoRestartPhaseCoefficientPartner,
      twoRestartPhaseIntrinsicBase,
      twoRestartPhaseFactorCoordinates] using ht
  constructor
  · simpa only [source, twoRestartCurrentParametricCoreState_zero] using h.2.1
  · have hcolumn := h.2.2.1
    change
      (fderiv ℝ
        (twoRestartCurrentIntrinsicPhysicalReturn source hcoprime qa.1)
        (twoRestartCurrentParametricCoreState source qa 0))
          (scalarHopfStateJoin source.restart_ge_two 0 1 0 0) =
        scalarHopfStateJoin source.restart_ge_two
          (2 * (scalarHopfDelta source.germ.coreRoot qa.1).eval c.1 /
            twoRestartGeneralFactorC source qa.1 c) 1 0 0 at hcolumn
    rw [hcroot, hC] at hcolumn
    simpa only [source, twoRestartCurrentParametricCoreState_zero] using hcolumn

set_option maxHeartbeats 4000000 in
/-- The recovery-coordinate remainder vanishes at the moving fixed sheet,
and its derivative vanishes in every weight-one core direction. -/
theorem twoRestartCurrentPhysicalRemainderA_eventually_zero_coreFderiv
    {r : ℕ}
    (configuration : TwoRestartRealizedRegularHopfConfiguration r) :
    ∀ᶠ qa in nhds
        (configuration.source.parameter,
          configuration.source.germ.recovery configuration.source.parameter),
      twoRestartCurrentPhysicalRemainderA configuration qa 0 = 0 ∧
      ∀ x : CoreDisplacement r,
        (fderiv ℝ (twoRestartCurrentPhysicalRemainderA configuration qa) 0)
          (x, 0) = 0 := by
  let regular := configuration.regular
  let source := configuration.regular.source
  filter_upwards [
    twoRestartCurrentPhysicalRemainders_eventually_analyticAt configuration,
    twoRestartCurrentParametricCoreReturn_tangentFace_eventually regular,
    twoRestartCurrentPhysicalReturn_normalColumn_fixedSheet_eventually regular]
      with qa hsmooth hface hnormal
  let i0 : Fin r :=
    ⟨0, by have hr := source.restart_ge_four; omega⟩
  let e : CoreDisplacement r := Pi.single i0 1
  let normal : State r :=
    scalarHopfStateJoin source.restart_ge_two 0 1 0 0
  let k : ℝ :=
    2 * (scalarHopfDelta source.germ.coreRoot qa.1).eval qa.2 / source.C0
  have hfaceZero := hface.self_of_nhds (by simp)
  have hfixed : twoRestartCurrentParametricCoreReturn
      source regular.phase_coprime qa 0 =
        twoRestartCurrentParametricCoreState source qa 0 :=
    hfaceZero
  constructor
  · change twoRestartCurrentPhysicalRemainderA configuration qa
      ((0 : CoreDisplacement r), (0 : Fin 2 → ℝ)) = 0
    rw [twoRestartCurrentPhysicalRemainderA,
      twoRestartCurrentParametricPhysicalReturn_zeroExternal]
    change scalarHopfStateA
        (twoRestartCurrentParametricCoreReturn
          source regular.phase_coprime qa 0) - qa.2 - _ = 0
    rw [hfixed]
    simp [twoRestartCurrentParametricCoreState]
  · intro x
    let tangent : CoreDisplacement r := x - x i0 • e
    have he0 : e i0 = 1 := by
      simp [e]
    have htangent0 : tangent i0 = 0 := by
      simp [tangent, he0]

    have hnormalDeriv :
        (fderiv ℝ (twoRestartCurrentPhysicalRemainderA configuration qa) 0)
          (e, 0) = 0 := by
      let line : ℝ → WeightedDisplacement r := fun s ↦ (s • e, 0)
      let stateLine : ℝ → State r := fun s ↦
        twoRestartCurrentParametricPhysicalState source qa (line s)
      have hline : HasDerivAt line (e, 0) 0 := by
        have he : HasDerivAt (fun s : ℝ ↦ s • e) e 0 := by
          simpa using (hasDerivAt_id (x := (0 : ℝ))).smul_const e
        exact he.prodMk (hasDerivAt_const 0 0)
      have hlineZero : line 0 = 0 := by simp [line]
      have hstate : HasDerivAt stateLine normal 0 := by
        let blocks : ℝ →
            ((ℝ × ℝ) × ((Fin (r - 1) → ℝ) × (Fin 2 → ℝ))) := fun s ↦
          ((qa.2, (line s).1 i0),
            ((fun j ↦ source.germ.criticalB qa.1 j +
              (line s).1 ⟨(j : ℕ) + 1,
                by have hr := source.restart_ge_four; omega⟩), 0))
        have hA : HasDerivAt (fun _ : ℝ ↦ qa.2) 0 0 :=
          hasDerivAt_const 0 qa.2
        have hU : HasDerivAt (fun s ↦ (line s).1 i0) 1 0 := by
          have hc := (hasDerivAt_id (x := (0 : ℝ))).mul_const (e i0)
          simpa [line, he0] using hc
        have hB : HasDerivAt (fun s ↦ fun j : Fin (r - 1) ↦
            source.germ.criticalB qa.1 j +
              (line s).1 ⟨(j : ℕ) + 1,
                by have hr := source.restart_ge_four; omega⟩) 0 0 := by
          apply hasDerivAt_pi.2
          intro j
          have hne : i0 ≠ (⟨(j : ℕ) + 1,
              by have hr := source.restart_ge_four; omega⟩ : Fin r) := by
            intro heq
            have hv := congrArg Fin.val heq
            simp [i0] at hv
          have hz : e (⟨(j : ℕ) + 1,
              by have hr := source.restart_ge_four; omega⟩ : Fin r) = 0 := by
            simp [e, hne]
          have hc := ((hasDerivAt_id (x := (0 : ℝ))).mul_const
            (e (⟨(j : ℕ) + 1,
              by have hr := source.restart_ge_four; omega⟩ : Fin r))).const_add
                (source.germ.criticalB qa.1 j)
          simpa [line, hz] using hc
        have hExternal : HasDerivAt (fun _ : ℝ ↦ (0 : Fin 2 → ℝ)) 0 0 :=
          hasDerivAt_const 0 0
        have hblocks : HasDerivAt blocks ((0, 1), (0, 0)) 0 := by
          simpa only [blocks] using (hA.prodMk hU).prodMk (hB.prodMk hExternal)
        change HasDerivAt
          ((scalarHopfStateJoinCLM source.restart_ge_two) ∘ blocks) normal 0
        have hc := (scalarHopfStateJoinCLM source.restart_ge_two).hasFDerivAt
          |>.comp_hasDerivAt 0 hblocks
        simpa [normal, scalarHopfStateJoinCLM_apply] using hc
      have hstateZero : stateLine 0 =
          twoRestartCurrentFixedSheetState source qa.1 qa.2 := by
        change twoRestartCurrentParametricPhysicalState source qa (line 0) = _
        rw [hlineZero]
        exact twoRestartCurrentParametricPhysicalState_zero source qa
      have hreturn : HasDerivAt
          (fun s ↦ twoRestartCurrentIntrinsicPhysicalReturn
            source regular.phase_coprime qa.1 (stateLine s))
          (scalarHopfStateJoin source.restart_ge_two k 1 0 0) 0 := by
        have hc := hnormal.1.hasFDerivAt.comp_hasDerivAt_of_eq
          0 hstate hstateZero.symm
        have hcol :
            (fderiv ℝ
              (twoRestartCurrentIntrinsicPhysicalReturn
                source regular.phase_coprime qa.1)
              (twoRestartCurrentFixedSheetState source qa.1 qa.2)) normal =
              scalarHopfStateJoin source.restart_ge_two k 1 0 0 := by
          simpa only [normal, k] using hnormal.2
        exact hc.congr_deriv hcol
      have hreturnA : HasDerivAt
          (fun s ↦ scalarHopfStateA
            (twoRestartCurrentParametricPhysicalReturn regular qa (line s)))
          k 0 := by
        change HasDerivAt
          (fun s ↦ scalarHopfStateA
            (twoRestartCurrentIntrinsicPhysicalReturn
              source regular.phase_coprime qa.1 (stateLine s))) k 0
        have hc := hasDerivAt_pi.1 hreturn 0
        change HasDerivAt
          (fun s ↦ scalarHopfStateA
            (twoRestartCurrentIntrinsicPhysicalReturn
              source regular.phase_coprime qa.1 (stateLine s)))
          (scalarHopfStateA
            (scalarHopfStateJoin source.restart_ge_two k 1 0 0)) 0 at hc
        simpa only [scalarHopfStateA_stateJoin] using hc
      have hcore : HasDerivAt (fun s ↦ (line s).1 i0) 1 0 := by
        have hc := (hasDerivAt_id (x := (0 : ℝ))).mul_const (e i0)
        simpa [line, he0] using hc
      have hexplicit : HasDerivAt
          (fun s ↦ twoRestartCurrentPhysicalRemainderA
            configuration qa (line s)) 0 0 := by
        have ht := (hreturnA.sub_const qa.2).sub
          ((hasDerivAt_const (x := (0 : ℝ)) k).mul hcore)
        change HasDerivAt
          (fun s ↦
            scalarHopfStateA
                (twoRestartCurrentParametricPhysicalReturn regular qa (line s)) -
              qa.2 - k * (line s).1 i0) 0 0
        have hderiv : k - (0 * (line 0).1 i0 + k * 1) = 0 := by ring
        rw [hderiv] at ht
        change HasDerivAt
          (fun s ↦
            scalarHopfStateA
                (twoRestartCurrentParametricPhysicalReturn regular qa (line s)) -
              qa.2 - k * (line s).1 i0) 0 0 at ht
        exact ht
      have hchain : HasDerivAt
          (fun s ↦ twoRestartCurrentPhysicalRemainderA
            configuration qa (line s))
          ((fderiv ℝ
            (twoRestartCurrentPhysicalRemainderA configuration qa) 0)
              (e, 0)) 0 :=
        hsmooth.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
          0 hline hlineZero.symm
      exact hchain.unique hexplicit

    have htangentDeriv :
        (fderiv ℝ (twoRestartCurrentPhysicalRemainderA configuration qa) 0)
          (tangent, 0) = 0 := by
      let line : ℝ → WeightedDisplacement r := fun s ↦ (s • tangent, 0)
      have hline : HasDerivAt line (tangent, 0) 0 := by
        have ht : HasDerivAt (fun s : ℝ ↦ s • tangent) tangent 0 := by
          simpa using (hasDerivAt_id (x := (0 : ℝ))).smul_const tangent
        exact ht.prodMk (hasDerivAt_const 0 0)
      have hlineZero : line 0 = 0 := by simp [line]
      have hlineCore : Tendsto (fun s : ℝ ↦ s • tangent) (nhds 0) (nhds 0) :=
        by
          simpa using
            ((hasDerivAt_id (x := (0 : ℝ))).smul_const tangent
              ).continuousAt.tendsto
      have ezero : (fun s ↦
          twoRestartCurrentPhysicalRemainderA configuration qa (line s))
          =ᶠ[nhds 0] fun _ ↦ 0 := by
        filter_upwards [hlineCore.eventually hface] with s hs
        have hcoord : (s • tangent) i0 = 0 := by simp [htangent0]
        have hret := hs hcoord
        rw [twoRestartCurrentPhysicalRemainderA,
          twoRestartCurrentParametricPhysicalReturn_zeroExternal, hret]
        change scalarHopfStateA
              (twoRestartCurrentParametricCoreState source qa (s • tangent)) -
            qa.2 - k * (s • tangent) i0 = 0
        rw [hcoord]
        simp [twoRestartCurrentParametricCoreState]
      have hexplicit : HasDerivAt
          (fun s ↦ twoRestartCurrentPhysicalRemainderA
            configuration qa (line s)) 0 0 :=
        (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq
          ezero
      have hchain : HasDerivAt
          (fun s ↦ twoRestartCurrentPhysicalRemainderA
            configuration qa (line s))
          ((fderiv ℝ
            (twoRestartCurrentPhysicalRemainderA configuration qa) 0)
              (tangent, 0)) 0 :=
        hsmooth.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
          0 hline hlineZero.symm
      exact hchain.unique hexplicit

    let L := fderiv ℝ
      (twoRestartCurrentPhysicalRemainderA configuration qa) 0
    have hdecomp : (x, (0 : Fin 2 → ℝ)) =
        x i0 • (e, (0 : Fin 2 → ℝ)) + (tangent, 0) := by
      apply Prod.ext
      · simp [tangent]
      · simp
    rw [show (fderiv ℝ
        (twoRestartCurrentPhysicalRemainderA configuration qa) 0)
          (x, 0) = L (x, 0) by rfl,
      hdecomp, map_add, map_smul, hnormalDeriv, htangentDeriv]
    simp

end

end ProofProject
