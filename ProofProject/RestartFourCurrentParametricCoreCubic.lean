module

public import ProofProject.RestartFourCurrentParametricCoreTaylor

@[expose] public section


/-!
# Cubic core remainder on the moving restart-four fixed sheet

This is the parameter-uniform version of the mixed-Hessian step in the two-restart expansion.
The arbitrary-coefficient normal column is transported through the current
joint chart at every nearby `(q,a,B)` fixed-sheet point. Differentiating
that column in the three tangent directions eliminates the last mixed
quadratic terms.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter Set

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourCoreIncrement" => (Fin 4 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)

set_option maxHeartbeats 8000000

/-- The moving core increment has zero normal column at every nearby point
of the full moving fixed sheet. -/
theorem restartFourCurrentParametricCoreNormalColumnStable_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∀ᶠ x in nhds (0 : RestartFourCoreDisplacement),
        x 0 = 0 →
          (fderiv ℝ (restartFourCurrentParametricCoreIncrement d hd qa) x)
            restartFourCurrentCoreNormalBasis = 0 := by
  let pQA : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let pX : (ℝ × ℝ) × RestartFourCoreDisplacement :=
    (pQA, (0 : RestartFourCoreDisplacement))
  let state : ((ℝ × ℝ) × RestartFourCoreDisplacement) →
      RestartFourParameterState := restartFourCurrentParametricCoreJointState d
  let phase : ((ℝ × ℝ) × RestartFourCoreDisplacement) →
      ℝ × RestartFourPhaseCoefficientState :=
    restartFourCurrentIntrinsicScalarPhaseJoint d ∘ state
  let coeff : ((ℝ × ℝ) × RestartFourCoreDisplacement) →
      RestartFourParameterCoefficientState :=
    restartFourCurrentIntrinsicScalarToCoefficientJoint hd ∘ state
  have hstate : AnalyticAt ℝ state pX := by
    simpa only [state, pX, pQA] using
      restartFourCurrentParametricCoreJointState_analyticAt hd
  have hstateZero : state pX =
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
    simpa only [state, pX, pQA] using
      restartFourCurrentParametricCoreJointState_base d
  have hstateTendsto : Tendsto state (nhds pX)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    simpa only [hstateZero] using hstate.continuousAt.tendsto
  have hphase : AnalyticAt ℝ phase pX := by
    change AnalyticAt ℝ
      (restartFourCurrentIntrinsicScalarPhaseJoint d ∘ state) pX
    exact (restartFourCurrentIntrinsicScalarPhaseJoint_analyticAt hd).comp_of_eq
      hstate hstateZero
  have hphaseZero : phase pX = restartFourPhaseCoordinateJointMap d
      (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
    change restartFourCurrentIntrinsicScalarPhaseJoint d (state pX) = _
    rw [hstateZero]
    exact restartFourCurrentIntrinsicScalarPhaseJoint_base hd
  have hphaseTendsto : Tendsto phase (nhds pX)
      (nhds (restartFourPhaseCoordinateJointMap d
        (d.qStar,
          restartFourPhaseCoefficientBase (d.alpha d.qStar)))) := by
    simpa only [hphaseZero] using hphase.continuousAt.tendsto
  have hcoeff : AnalyticAt ℝ coeff pX := by
    change AnalyticAt ℝ
      (restartFourCurrentIntrinsicScalarToCoefficientJoint hd ∘ state) pX
    exact
      (restartFourCurrentIntrinsicScalarToCoefficientJoint_analyticAt hd
        ).comp_of_eq hstate hstateZero
  have hcoeffZero : coeff pX =
      (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
    change restartFourCurrentIntrinsicScalarToCoefficientJoint hd (state pX) = _
    rw [hstateZero]
    exact restartFourCurrentIntrinsicScalarToCoefficientJoint_base hd
  have hcoeffTendsto : Tendsto coeff (nhds pX)
      (nhds (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar))) := by
    simpa only [hcoeffZero] using hcoeff.continuousAt.tendsto
  have hqaTendsto : Tendsto
      (fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦ qax.1)
      (nhds pX) (nhds pQA) := continuousAt_fst
  have hqTendsto : Tendsto
      (fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦ qax.1.1)
      (nhds pX) (nhds d.qStar) :=
    continuousAt_fst.comp continuousAt_fst
  have etarget : ∀ᶠ qax in nhds pX,
      restartFourCurrentIntrinsicScalarPhaseJoint d (state qax) ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).target :=
    hstateTendsto.eventually
      (restartFourCurrentIntrinsicScalarPhaseJoint_eventually_mem_target hd)
  have esource : ∀ᶠ qax in nhds pX,
      coeff qax ∈ (restartFourPhaseCoordinateJointHomeomorph hd).source :=
    hcoeffTendsto.eventually
      ((restartFourPhaseCoordinateJointHomeomorph hd).open_source.mem_nhds
        (restartFourPhaseCoordinateJointBase_mem_source hd))
  have eopen : ∀ᶠ qax in nhds pX,
      ∀ᶠ qc in nhds (coeff qax), RestartFourPhaseOpenTripleData d qc :=
    hcoeffTendsto.eventually
      (restartFourPhaseOpenTripleData_eventually hd).eventually_nhds
  have einverse : ∀ᶠ qax in nhds pX,
      AnalyticAt ℝ
        (fun qy : ℝ × RestartFourPhaseCoefficientState ↦
          restartFourCurrentPhaseCoordinateInverse hd qy.1 qy.2)
        (phase qax) :=
    hphaseTendsto.eventually
      (restartFourCurrentPhaseCoordinateInverse_joint_analyticAt_base hd
        ).eventually_analyticAt
  have ereturnDiff : ∀ᶠ qax in nhds pX,
      DifferentiableAt ℝ
        (restartFourCurrentZeroExternalReturnRestriction hd) (state qax) :=
    (hstateTendsto.eventually
      (restartFourCurrentZeroExternalReturnRestriction_analyticAt hd
        ).eventually_analyticAt).mono fun _ h ↦ h.differentiableAt
  have eactual : ∀ᶠ qax in nhds pX,
      restartFourCurrentZeroExternalReturnRestriction hd =ᶠ[nhds (state qax)]
        restartFourCurrentZeroExternalTwoStepRestriction hd :=
    hstateTendsto.eventually
      (restartFourCurrentZeroExternalReturnRestriction_eventuallyEq_twoStep hd
        ).eventually_nhds
  have eincrementDiff : ∀ᶠ qax in nhds pX,
      DifferentiableAt ℝ
        (restartFourCurrentParametricCoreIncrement d hd qax.1) qax.2 :=
    (restartFourCurrentParametricCoreIncrement_joint_analyticAt hd
      ).eventually_analyticAt.mono fun qax h ↦ by
        have hins : AnalyticAt ℝ
            (fun x : RestartFourCoreDisplacement ↦ (qax.1, x)) qax.2 :=
          analyticAt_const.prod analyticAt_id
        have hc := h.comp hins
        have hcd := hc.differentiableAt
        change DifferentiableAt ℝ
          (restartFourCurrentParametricCoreIncrement d hd qax.1) qax.2 at hcd
        exact hcd
  have ehq : ∀ᶠ qax in nhds pX, qax.1.1 ∈ restartFourQInterval :=
    hqTendsto.eventually (restartFour_eventually_parameter_mem hd)
  have erootNe : ∀ᶠ qax in nhds pX,
      ∀ i : Fin 6, restartFourCoreRoot d qax.1.1 i ≠ qax.1.2 :=
    hqaTendsto.eventually (restartFourCoreRoot_ne_fixedSheet_eventually hd)
  have ecolumn : ∀ᶠ qax in nhds pX,
      qax.2 0 = 0 →
        (fderiv ℝ
          (restartFourCurrentParametricCoreIncrement d hd qax.1) qax.2)
            restartFourCurrentCoreNormalBasis = 0 := by
    filter_upwards [etarget, esource, eopen, einverse, ereturnDiff,
      eactual, eincrementDiff, ehq, erootNe] with
        qax htarget hsource hopen hinverse hreturnDiff hactual
          hincrementDiff hq hrootNe
    intro hx
    let q := qax.1.1
    let a := qax.1.2
    let x := qax.2
    let y := (restartFourCurrentIntrinsicScalarPhaseJoint d (state qax)).2
    let c := restartFourCurrentPhaseCoordinateInverse hd q y
    have htarget' : (q, y) ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).target := by
      simpa only [phase, state, Function.comp_apply,
        restartFourCurrentIntrinsicScalarPhaseJoint,
        restartFourCurrentParametricCoreJointState, q, y] using htarget
    have hsource' : (q, c) ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).source := by
      simpa only [coeff, phase, state, Function.comp_apply,
        restartFourCurrentIntrinsicScalarToCoefficientJoint,
        restartFourCurrentIntrinsicScalarPhaseJoint,
        restartFourCurrentParametricCoreJointState, q, y, c] using hsource
    have hopen' : ∀ᶠ qc in nhds (q, c),
        RestartFourPhaseOpenTripleData d qc := by
      simpa only [coeff, phase, state, Function.comp_apply,
        restartFourCurrentIntrinsicScalarToCoefficientJoint,
        restartFourCurrentIntrinsicScalarPhaseJoint,
        restartFourCurrentParametricCoreJointState, q, y, c] using hopen
    have hinverse' : AnalyticAt ℝ
        (fun qy : ℝ × RestartFourPhaseCoefficientState ↦
          restartFourCurrentPhaseCoordinateInverse hd qy.1 qy.2)
        (q, y) := by
      simpa only [phase, state, Function.comp_apply,
        restartFourCurrentIntrinsicScalarPhaseJoint,
        restartFourCurrentParametricCoreJointState, q, y] using hinverse
    have hright : restartFourPhaseCoordinateMap d q c = y := by
      simpa only [c] using
        restartFourCurrentPhaseCoordinateInverse_right_inv hd htarget'
    have hrootNormal : c.1 = a ∧
        (restartFourPhaseCoordinateMap d q c).2 0 = x 0 := by
      constructor
      · have ht := congrArg Prod.fst hright
        simpa [y, state, q, a, restartFourPhaseCoordinateMap,
          restartFourCurrentIntrinsicScalarPhaseJoint,
          restartFourIntrinsicPhaseState,
          restartFourCurrentIntrinsicScalarToRawState,
          restartFourCurrentParametricCoreJointState,
          restartFourCurrentParametricCoreState] using ht
      · have ht := congrArg
          (fun z : RestartFourPhaseCoefficientState ↦ z.2 0) hright
        simpa [y, state, q, x,
          restartFourCurrentIntrinsicScalarPhaseJoint,
          restartFourIntrinsicPhaseState,
          restartFourCurrentIntrinsicScalarToRawState,
          restartFourCurrentParametricCoreJointState,
          restartFourCurrentParametricCoreState] using ht
    have hzero : (restartFourPhaseCoordinateMap d q c).2 0 = 0 :=
      hrootNormal.2.trans (by simpa only [x] using hx)
    have hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ c.1 := by
      intro i
      rw [hrootNormal.1]
      simpa only [q, a] using hrootNe i
    have htriple : RestartFourPhaseOpenTripleData d (q, c) :=
      hopen'.self_of_nhds
    have hfixed : RestartFourPhaseFixedSheetRegularData d (q, c) :=
      restartFourPhaseFixedSheetRegularData_of_openNonzero hd
        htriple.parameter_mem htriple.first htriple.second htriple.returned hzero
    have hroot (i : Fin 6) : AnalyticAt ℝ
        (fun q' ↦ restartFourCoreRoot d q' i) q := by
      let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (restartFourCoreIndex i)
      change AnalyticAt ℝ (proj ∘ d.minusRoots) q
      exact (proj.analyticAt _).comp (hd.1 q hq)
    obtain ⟨v, hv⟩ :=
      restartFourPhaseCoordinateMap_fderiv_surjective_of_inverse
        hd htarget' hinverse' hroot hfixed.regular.first
          (t := (0, ![(1 : ℝ), 0, 0, 0]))
    have hreconstruct :
        restartFourCurrentIntrinsicRawToScalarState d q
            (restartFourIntrinsicStateOfPhaseExternal
              (restartFourPhaseCoordinateMap d q c) ![0, 0]) =
          restartFourCurrentParametricCoreState d qax.1 x := by
      rw [hright]
      funext i
      fin_cases i <;>
        simp [y, state, q, x,
          restartFourCurrentIntrinsicScalarPhaseJoint,
          restartFourIntrinsicPhaseState,
          restartFourIntrinsicStateOfPhaseExternal,
          restartFourCurrentIntrinsicScalarToRawState,
          restartFourCurrentIntrinsicRawToScalarState,
          restartFourCurrentParametricCoreJointState,
          restartFourCurrentParametricCoreState] <;>
        ring
    have hreturnDiff' : DifferentiableAt ℝ
        (restartFourCurrentZeroExternalReturnRestriction hd)
        (restartFourGeneralNormalParameterInput d q c v 0) := by
      rw [restartFourGeneralNormalParameterInput_zero, hreconstruct]
      simpa only [state, q, x,
        restartFourCurrentParametricCoreJointState] using hreturnDiff
    have hactual' : restartFourCurrentZeroExternalReturnRestriction hd =ᶠ[
        nhds (restartFourGeneralNormalParameterInput d q c v 0)]
        restartFourCurrentZeroExternalTwoStepRestriction hd := by
      rw [restartFourGeneralNormalParameterInput_zero, hreconstruct]
      simpa only [state, q, x,
        restartFourCurrentParametricCoreJointState] using hactual
    have hcolumn :=
      restartFourCurrentZeroExternalReturnRestriction_fderiv_normal_of_generalCoefficient_at
        hd hroot hroot_ne hopen' hsource' hzero hv hreturnDiff' hactual'
    dsimp only at hcolumn
    rw [restartFourGeneralNormalParameterInput_zero, hreconstruct] at hcolumn
    exact
      restartFourCurrentParametricCoreIncrement_fderiv_normal_eq_zero_of_returnColumn
        hd (by simpa only [state, q, x,
          restartFourCurrentParametricCoreJointState] using hreturnDiff)
        hcolumn hincrementDiff
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp ecolumn
  filter_upwards [hU] with qa hqa
  filter_upwards [hV] with x hx
  have hpair : (qa, x) ∈ U ×ˢ V := ⟨hqa, hx⟩
  exact hUV hpair

/-- A finite-dimensional Hadamard/Taylor lemma in the precise four-core
geometry used here.  Vanishing on the tangent sheet and constancy of the
normal column eliminate all Hessian terms except the pure normal one. -/
private theorem core_cubic_isBigO_of_sheet_columns
    (f : RestartFourCoreDisplacement → RestartFourCoreIncrement)
    (v : RestartFourCoreIncrement)
    (hanalytic : AnalyticAt ℝ f 0)
    (hzero : f 0 = 0)
    (hfirst : ∀ x, (fderiv ℝ f 0) x = 0)
    (htangent : ∀ t : RestartFourCoreDisplacement, t 0 = 0 →
      (fun s : ℝ ↦ f (s • t)) =ᶠ[nhds 0] fun _ ↦ 0)
    (hstable : ∀ᶠ x in nhds (0 : RestartFourCoreDisplacement),
      x 0 = 0 →
        (fderiv ℝ f x) restartFourCurrentCoreNormalBasis = 0)
    (hpure : (2 : ℝ)⁻¹ •
      (fderiv ℝ (fderiv ℝ f) 0)
        restartFourCurrentCoreNormalBasis
        restartFourCurrentCoreNormalBasis = v) :
    (fun x : RestartFourCoreDisplacement ↦ f x - x 0 ^ 2 • v) =O[nhds 0]
      (fun x : RestartFourCoreDisplacement ↦ ‖x‖ ^ 3) := by
  let H := fderiv ℝ (fderiv ℝ f) 0
  let e := restartFourCurrentCoreNormalBasis
  let tangent : RestartFourCoreDisplacement → RestartFourCoreDisplacement :=
    fun x ↦ x - x 0 • e
  have hsmooth : ContDiffAt ℝ 3 f 0 := hanalytic.contDiffAt
  have hHsymm (x y : RestartFourCoreDisplacement) : H x y = H y x := by
    have htwo : ContDiffAt ℝ 2 f 0 := hanalytic.contDiffAt
    exact (htwo.isSymmSndFDerivAt (by norm_num)) x y
  have htangentZero (x : RestartFourCoreDisplacement) : tangent x 0 = 0 := by
    change x 0 - x 0 * 1 = 0
    ring
  have htangentH (t : RestartFourCoreDisplacement) (ht : t 0 = 0) :
      H t t = 0 := by
    have hhess :=
      fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine
        (hanalytic.contDiffAt (n := 2)) (v := t)
    have heq :
        (fun s : ℝ ↦ f (sixNodeCoordinateLine 0 t s)) =ᶠ[nhds 0]
          fun _ ↦ 0 := by
      simpa [sixNodeCoordinateLine] using htangent t ht
    rw [heq.iteratedDeriv_eq 2] at hhess
    change H t t = 0
    simpa using hhess
  have hmixed (t : RestartFourCoreDisplacement) (ht : t 0 = 0) :
      H e t = 0 := by
    let D := fderiv ℝ f
    let line : ℝ → RestartFourCoreDisplacement := fun s ↦ s • t
    have hD1 : ContDiffAt ℝ 1 D 0 := by
      exact (hanalytic.contDiffAt (n := 2)).fderiv_right
        (m := 1) (by norm_num)
    have hline : HasDerivAt line t 0 := by
      simpa [line] using (hasDerivAt_id (x := (0 : ℝ))).smul_const t
    have hlineZero : line 0 = 0 := by simp [line]
    have hDline : HasDerivAt (fun s ↦ D (line s)) (H t) 0 := by
      exact hD1.differentiableAt (by norm_num)
        |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
    have he : HasDerivAt (fun _ : ℝ ↦ e)
        (0 : RestartFourCoreDisplacement) 0 := hasDerivAt_const 0 e
    have hcolumn : HasDerivAt (fun s ↦ D (line s) e) (H t e) 0 := by
      simpa using hDline.clm_apply he
    have hlineTendsto : Tendsto line (nhds 0) (nhds 0) := by
      simpa only [hlineZero] using hline.continuousAt.tendsto
    have hevent : (fun s ↦ D (line s) e) =ᶠ[nhds 0]
        fun _ ↦ (0 : RestartFourCoreIncrement) := by
      filter_upwards [hlineTendsto.eventually hstable] with s hs
      exact hs (by simp [line, ht])
    have hconst : HasDerivAt (fun s ↦ D (line s) e) 0 0 :=
      (hasDerivAt_const (x := (0 : ℝ))
        (0 : RestartFourCoreIncrement)).congr_of_eventuallyEq hevent
    have hte : H t e = 0 := hcolumn.unique hconst
    exact (hHsymm e t).trans hte
  have hquadratic (x : RestartFourCoreDisplacement) :
      (2 : ℝ)⁻¹ • H x x = x 0 ^ 2 • v := by
    let t := tangent x
    let u := x 0
    have hx : x = u • e + t := by
      simp [u, t, tangent]
    have ht0 : t 0 = 0 := htangentZero x
    have htt : H t t = 0 := htangentH t ht0
    have het : H e t = 0 := hmixed t ht0
    have hte : H t e = 0 := by rw [hHsymm t e, het]
    have hpure' : (2 : ℝ)⁻¹ • H e e = v := by
      simpa only [H, e] using hpure
    calc
      (2 : ℝ)⁻¹ • H x x =
          (2 : ℝ)⁻¹ • (u ^ 2 • H e e) := by
            rw [hx]
            simp only [map_add, map_smul, add_apply, smul_apply]
            rw [htt, het, hte]
            module
      _ = u ^ 2 • ((2 : ℝ)⁻¹ • H e e) := by module
      _ = u ^ 2 • v := by rw [hpure']
  have htaylor := ContDiffAt.cubic_remainder_fderiv_isBigO hsmooth
  have heq :
      (fun x : RestartFourCoreDisplacement ↦
        f x - f 0 - (fderiv ℝ f 0) (x - 0) -
          (2 : ℝ)⁻¹ • H (x - 0) (x - 0)) =
      fun x ↦ f x - x 0 ^ 2 • v := by
    funext x
    rw [hzero, hfirst, hquadratic]
    simp [H]
  rw [heq] at htaylor
  simpa only [sub_zero] using htaylor

/-- In every nearby fibre the moving increment vanishes identically on
each sufficiently short line tangent to the fixed sheet. -/
theorem restartFourCurrentParametricCoreIncrement_tangentLine_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∀ t : RestartFourCoreDisplacement, t 0 = 0 →
        (fun s : ℝ ↦
          restartFourCurrentParametricCoreIncrement d hd qa (s • t)) =ᶠ[
            nhds 0] fun _ ↦ 0 := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let base : (ℝ × ℝ) → RestartFourParameterState :=
    restartFourCurrentQuadraticCoefficientBase d
  have hbase : Tendsto base (nhds p)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    change ContinuousAt (restartFourCurrentQuadraticCoefficientBase d) p
    exact (restartFourCurrentQuadraticCoefficientBase_analyticAt hd).continuousAt
  have efixed : ∀ᶠ qa in nhds p,
      ∀ᶠ qz in nhds (base qa),
        qz.2 1 = 0 → qz.2 5 = 0 → qz.2 6 = 0 →
          restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2 =
            qz.2 :=
    hbase.eventually
      (restartFourCurrentCertifiedIntrinsicScalarReturn_eventually_fixedSheet hd
        ).eventually_nhds
  filter_upwards [efixed] with qa hfixed
  intro t ht
  let line : ℝ → RestartFourCoreDisplacement := fun s ↦ s • t
  let qzLine : ℝ → RestartFourParameterState := fun s ↦
    (qa.1, restartFourCurrentParametricCoreState d qa (line s))
  have hline : Tendsto line (nhds 0)
      (nhds (0 : RestartFourCoreDisplacement)) := by
    have hdline : HasDerivAt line t 0 := by
      simpa [line] using (hasDerivAt_id (x := (0 : ℝ))).smul_const t
    simpa [line] using hdline.continuousAt.tendsto
  have hqz : Tendsto qzLine (nhds 0) (nhds (base qa)) := by
    have hstate := (restartFourCurrentParametricCoreState_analyticAt d qa 0
      ).continuousAt.tendsto.comp hline
    have hstateZero := restartFourCurrentParametricCoreState_zero d qa
    change Tendsto
      (fun s ↦ restartFourCurrentParametricCoreState d qa (line s))
      (nhds 0)
      (nhds (restartFourCurrentParametricCoreState d qa 0)) at hstate
    rw [hstateZero] at hstate
    have htend : Tendsto qzLine (nhds 0)
        (nhds (qa.1,
          restartFourAffineFixedSheetState (restartFourCriticalB d qa.1) qa.2)) :=
      tendsto_const_nhds.prodMk_nhds hstate
    simpa only [qzLine, base, restartFourCurrentQuadraticCoefficientBase] using htend
  have ereturn := hqz.eventually hfixed
  filter_upwards [ereturn] with s hs
  have hu : (qzLine s).2 1 = 0 := by
    simp [qzLine, line, restartFourCurrentParametricCoreState, ht]
  have he0 : (qzLine s).2 5 = 0 := by
    simp [qzLine, restartFourCurrentParametricCoreState]
  have he1 : (qzLine s).2 6 = 0 := by
    simp [qzLine, restartFourCurrentParametricCoreState]
  have hr := hs hu he0 he1
  have hproj : restartFourCurrentZeroExternalProjection (qzLine s) = qzLine s := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [restartFourCurrentZeroExternalProjection, qzLine,
          restartFourCurrentParametricCoreState]
  have hreturn : restartFourCurrentParametricCoreReturn d hd qa (line s) =
      restartFourCurrentParametricCoreState d qa (line s) := by
    unfold restartFourCurrentParametricCoreReturn
      restartFourCurrentZeroExternalReturnRestriction
    rw [show (qa.1, restartFourCurrentParametricCoreState d qa (line s)) =
        qzLine s by rfl, hproj]
    simpa only [qzLine] using hr
  change restartFourCurrentParametricCoreIncrement d hd qa (line s) = 0
  unfold restartFourCurrentParametricCoreIncrement
  rw [hreturn]
  funext i
  fin_cases i <;>
    simp [line, restartFourCurrentParametricCoreState, ht]

private theorem iteratedDeriv_clm_comp_two
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun s ↦ L (f s)) x =
      L (iteratedDeriv 2 f x) := by
  change iteratedDeriv 2 (L ∘ f) x = _
  rw [iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hf (by norm_num),
    iteratedDeriv_eq_iteratedFDeriv]
  rfl

/-- The pure-normal Hessian in a moving fibre is the normal/tangent
projection of the jointly defined current return Hessian. -/
theorem restartFourCurrentParametricCoreIncrement_secondFDeriv_pureNormal
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ)
    (hfiber : AnalyticAt ℝ
      (restartFourCurrentParametricCoreIncrement d hd qa) 0)
    (hjoint : AnalyticAt ℝ
      (restartFourCurrentIntrinsicJointChartReturn d hd)
      (restartFourCurrentQuadraticCoefficientBase d qa)) :
    (fderiv ℝ
        (fderiv ℝ (restartFourCurrentParametricCoreIncrement d hd qa)) 0)
        restartFourCurrentCoreNormalBasis
        restartFourCurrentCoreNormalBasis =
      restartFourCurrentCoreOutputCLM
        ((fderiv ℝ
          (fderiv ℝ (restartFourCurrentIntrinsicJointChartReturn d hd))
          (restartFourCurrentQuadraticCoefficientBase d qa))
          restartFourCurrentIntrinsicNormalDirection
          restartFourCurrentIntrinsicNormalDirection) := by
  let e := restartFourCurrentCoreNormalBasis
  let normal := restartFourCurrentIntrinsicNormalDirection
  let p : RestartFourParameterState :=
    restartFourCurrentQuadraticCoefficientBase d qa
  let b : RestartFourCoreIncrement := ![0,
    restartFourCriticalB d qa.1 0,
    restartFourCriticalB d qa.1 1,
    restartFourCriticalB d qa.1 2]
  let coreLine : ℝ → RestartFourCoreDisplacement :=
    sixNodeCoordinateLine 0 e
  let jointLine : ℝ → RestartFourParameterState :=
    sixNodeCoordinateLine p normal
  let identityLine : ℝ → RestartFourCoreIncrement :=
    sixNodeCoordinateLine b e
  have hnormal : normal =
      (0, ![0, 1, 0, 0, 0, 0, 0]) := by
    apply Prod.ext
    · rfl
    · funext i
      change (if i = (1 : Fin 7) then 1 else 0) = _
      fin_cases i <;> norm_num
  have hstate (s : ℝ) :
      restartFourCurrentParametricCoreState d qa (coreLine s) =
        (jointLine s).2 := by
    funext i
    fin_cases i <;>
      simp [coreLine, jointLine, p, hnormal, e,
        restartFourCurrentCoreNormalBasis,
        sixNodeCoordinateLine,
        restartFourCurrentParametricCoreState,
        restartFourCurrentQuadraticCoefficientBase,
        restartFourAffineFixedSheetState]
  have hq (s : ℝ) : (jointLine s).1 = qa.1 := by
    simp [jointLine, p, normal,
      restartFourCurrentIntrinsicNormalDirection,
      restartFourCurrentQuadraticCoefficientBase,
      sixNodeCoordinateLine]
  have hproj (s : ℝ) :
      restartFourCurrentZeroExternalProjection (jointLine s) = jointLine s := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [restartFourCurrentZeroExternalProjection, jointLine, p, normal,
          hnormal, restartFourCurrentQuadraticCoefficientBase,
          restartFourAffineFixedSheetState, sixNodeCoordinateLine]
  have hreturnEq (s : ℝ) :
      restartFourCurrentParametricCoreReturn d hd qa (coreLine s) =
        restartFourCurrentIntrinsicJointChartReturn d hd (jointLine s) := by
    unfold restartFourCurrentParametricCoreReturn
      restartFourCurrentZeroExternalReturnRestriction
      restartFourCurrentIntrinsicJointChartReturn
    rw [hstate, ← hq s, hproj]
  have hfun :
      (fun s ↦ restartFourCurrentParametricCoreIncrement d hd qa (coreLine s)) =
        fun s ↦ restartFourCurrentCoreOutputCLM
            (restartFourCurrentIntrinsicJointChartReturn d hd (jointLine s)) -
          identityLine s := by
    funext s
    unfold restartFourCurrentParametricCoreIncrement
    rw [hreturnEq]
    funext i
    fin_cases i <;>
      simp [restartFourCurrentCoreOutputCLM_apply,
        identityLine, b, e, restartFourCurrentCoreNormalBasis,
        coreLine, sixNodeCoordinateLine]
  have hincSmooth : ContDiffAt ℝ 2
      (restartFourCurrentParametricCoreIncrement d hd qa) 0 :=
    hfiber.contDiffAt
  have hjointSmooth : ContDiffAt ℝ 2
      (restartFourCurrentIntrinsicJointChartReturn d hd) p := by
    simpa only [p] using hjoint.contDiffAt (n := 2)
  have hcoreLineSmooth : ContDiffAt ℝ 2 coreLine 0 :=
    contDiffAt_sixNodeCoordinateLine_two 0 e
  have hjointLineSmooth : ContDiffAt ℝ 2 jointLine 0 :=
    contDiffAt_sixNodeCoordinateLine_two p normal
  have hjointAlongSmooth : ContDiffAt ℝ 2
      (fun s ↦ restartFourCurrentIntrinsicJointChartReturn d hd
        (jointLine s)) 0 := by
    have hout : ContDiffAt ℝ 2
        (restartFourCurrentIntrinsicJointChartReturn d hd) (jointLine 0) := by
      simpa [jointLine, sixNodeCoordinateLine] using hjointSmooth
    change ContDiffAt ℝ 2
      (restartFourCurrentIntrinsicJointChartReturn d hd ∘ jointLine) 0
    exact hout.comp 0 hjointLineSmooth
  have hselectedSmooth : ContDiffAt ℝ 2
      (fun s ↦ restartFourCurrentCoreOutputCLM
        (restartFourCurrentIntrinsicJointChartReturn d hd (jointLine s))) 0 := by
    change ContDiffAt ℝ 2
      (restartFourCurrentCoreOutputCLM ∘
        fun s ↦ restartFourCurrentIntrinsicJointChartReturn d hd
          (jointLine s)) 0
    exact restartFourCurrentCoreOutputCLM.contDiff.contDiffAt.comp 0
      hjointAlongSmooth
  have hidentitySmooth : ContDiffAt ℝ 2 identityLine 0 :=
    contDiffAt_sixNodeCoordinateLine_two b e
  have hincHessian :=
    fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine
      hincSmooth (v := e)
  have hjointHessian :=
    fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine
      hjointSmooth (v := normal)
  have hiter :
      iteratedDeriv 2
          (fun s ↦ restartFourCurrentParametricCoreIncrement d hd qa
            (coreLine s)) 0 =
        restartFourCurrentCoreOutputCLM
          (iteratedDeriv 2
            (fun s ↦ restartFourCurrentIntrinsicJointChartReturn d hd
              (jointLine s)) 0) := by
    rw [hfun]
    rw [show (fun s ↦ restartFourCurrentCoreOutputCLM
          (restartFourCurrentIntrinsicJointChartReturn d hd (jointLine s)) -
        identityLine s) =
        (fun s ↦ restartFourCurrentCoreOutputCLM
          (restartFourCurrentIntrinsicJointChartReturn d hd (jointLine s))) -
            identityLine by rfl]
    rw [iteratedDeriv_sub hselectedSmooth hidentitySmooth]
    rw [iteratedDeriv_clm_comp_two restartFourCurrentCoreOutputCLM
      hjointAlongSmooth]
    rw [iteratedDeriv_two_sixNodeCoordinateLine]
    simp
  rw [hincHessian, hiter, ← hjointHessian]

/-- Parameter-uniform core conclusion: at every point of one common
nearby `(q,a)` sheet, subtracting the actual `U²` coefficient vector leaves
an ordinary cubic remainder in `(U,B-Bcrit(q))`. -/
theorem restartFourCurrentParametricCoreIncrement_sub_retained_isBigO_cubic_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      (fun x : RestartFourCoreDisplacement ↦
        restartFourCurrentParametricCoreIncrement d hd qa x -
          x 0 ^ 2 •
            ![restartFourCurrentActualBeta d hd qa,
              restartFourCurrentActualQTwo d hd qa 0,
              restartFourCurrentActualQTwo d hd qa 1,
              restartFourCurrentActualQTwo d hd qa 2]) =O[nhds 0]
        (fun x : RestartFourCoreDisplacement ↦ ‖x‖ ^ 3) := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let base : (ℝ × ℝ) → RestartFourParameterState :=
    restartFourCurrentQuadraticCoefficientBase d
  have hbase : Tendsto base (nhds p)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    change ContinuousAt (restartFourCurrentQuadraticCoefficientBase d) p
    exact (restartFourCurrentQuadraticCoefficientBase_analyticAt hd).continuousAt
  have ejoint : ∀ᶠ qa in nhds p,
      AnalyticAt ℝ (restartFourCurrentIntrinsicJointChartReturn d hd)
        (base qa) :=
    hbase.eventually
      (restartFourCurrentCertifiedIntrinsicScalarReturn_joint_analyticAt hd
        ).eventually_analyticAt
  have efiber : ∀ᶠ qa in nhds p,
      AnalyticAt ℝ
        (restartFourCurrentParametricCoreIncrement d hd qa) 0 :=
    (restartFourCurrentParametricCoreIncrement_eventually_analyticAt hd).mono
      fun _ h ↦ h.self_of_nhds
  filter_upwards [ejoint, efiber,
    restartFourCurrentParametricCoreIncrement_eventually_zero hd,
    restartFourCurrentParametricCoreIncrement_eventually_fderiv_zero hd,
    restartFourCurrentParametricCoreIncrement_tangentLine_eventually hd,
    restartFourCurrentParametricCoreNormalColumnStable_eventually hd] with
      qa hjoint hfiber hzero hfirst htangent hstable
  let retained : RestartFourCoreIncrement :=
    ![restartFourCurrentActualBeta d hd qa,
      restartFourCurrentActualQTwo d hd qa 0,
      restartFourCurrentActualQTwo d hd qa 1,
      restartFourCurrentActualQTwo d hd qa 2]
  have hpure : (2 : ℝ)⁻¹ •
      (fderiv ℝ
        (fderiv ℝ (restartFourCurrentParametricCoreIncrement d hd qa)) 0)
          restartFourCurrentCoreNormalBasis
          restartFourCurrentCoreNormalBasis = retained := by
    rw [restartFourCurrentParametricCoreIncrement_secondFDeriv_pureNormal
      hd qa hfiber (by simpa only [base] using hjoint)]
    funext i
    fin_cases i <;>
      simp [retained, restartFourCurrentActualBeta,
        restartFourCurrentActualQTwo,
        restartFourCurrentIntrinsicReturnSecondNormalDerivative,
        restartFourCurrentCoreOutputCLM,
        restartFourCurrentCoreOutputLinear_apply]
  simpa only [retained] using
    core_cubic_isBigO_of_sheet_columns
      (restartFourCurrentParametricCoreIncrement d hd qa) retained
      hfiber hzero hfirst htangent hstable hpure

end

end ProofProject
