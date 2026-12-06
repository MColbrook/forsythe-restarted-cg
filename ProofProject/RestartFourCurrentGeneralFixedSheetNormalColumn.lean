module

public import ProofProject.RestartFourPhaseGeneralRootColumn
public import ProofProject.RestartFourCurrentCoreMixedHessianFromColumn

@[expose] public section


/-!
# The current normal column on the full nearby fixed sheet

This transports the arbitrary-phase return jet through the selected current
scalar chart and proves the fixed-sheet column stability isolated by the
mixed-Hessian reduction.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourCoreIncrement" => (Fin 4 → ℝ)

set_option maxHeartbeats 8000000

/-- Exact left inverse of the selected phase chart at every point of its
source. -/
theorem restartFourCurrentPhaseCoordinateInverse_left_inv_of_source
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {c : RestartFourPhaseCoefficientState}
    (hsource : (q, c) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source) :
    restartFourCurrentPhaseCoordinateInverse hd q
        (restartFourPhaseCoordinateMap d q c) = c := by
  let e := restartFourPhaseCoordinateJointHomeomorph hd
  have hleft := e.left_inv hsource
  rw [restartFourPhaseCoordinateJointHomeomorph_coe hd] at hleft
  have hsnd := congrArg Prod.snd hleft
  simpa only [e, restartFourPhaseCoordinateJointMap,
    restartFourCurrentPhaseCoordinateInverse] using hsnd

/-- Along a coefficient line through any point of the selected source, the
current phase inverse is eventually the left inverse. -/
theorem restartFourCurrentPhaseCoordinateInverse_eventually_leftInv_line_general
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {c : RestartFourPhaseCoefficientState}
    (hsource : (q, c) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (v : RestartFourPhaseCoefficientState) :
    ∀ᶠ s in nhds (0 : ℝ),
      restartFourCurrentPhaseCoordinateInverse hd q
          (restartFourPhaseCoordinateMap d q (c + s • v)) =
        c + s • v := by
  let e := restartFourPhaseCoordinateJointHomeomorph hd
  let jointLine : ℝ → RestartFourParameterCoefficientState := fun s ↦
    (q, c + s • v)
  have hline : Tendsto jointLine (nhds 0) (nhds (q, c)) := by
    have hcoeff : HasDerivAt (fun s : ℝ ↦ c + s • v) v 0 := by
      simpa using
        ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c
    have hq : ContinuousAt (fun _ : ℝ ↦ q) 0 := continuousAt_const
    have ht := (hq.prodMk hcoeff.continuousAt).tendsto
    simpa [jointLine] using ht
  have esource : ∀ᶠ s in nhds (0 : ℝ), jointLine s ∈ e.source :=
    hline.eventually (e.open_source.mem_nhds (by
      simpa only [e] using hsource))
  filter_upwards [esource] with s hs
  have hleft := e.left_inv hs
  rw [restartFourPhaseCoordinateJointHomeomorph_coe hd] at hleft
  have hsnd := congrArg Prod.snd hleft
  simpa only [e, jointLine, restartFourPhaseCoordinateJointMap,
    restartFourCurrentPhaseCoordinateInverse] using hsnd

/-- The explicit zero-external two-step scalar restriction along an
arbitrary source coefficient line is the packed two-successor phase curve. -/
theorem restartFourCurrentZeroExternalTwoStepRestriction_line_eventuallyEq_general
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {c : RestartFourPhaseCoefficientState}
    (hsource : (q, c) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (v : RestartFourPhaseCoefficientState) :
    (fun s : ℝ ↦
      restartFourCurrentZeroExternalTwoStepRestriction hd
        (q, restartFourCurrentIntrinsicRawToScalarState d q
          (restartFourIntrinsicStateOfPhaseExternal
            (restartFourPhaseCoordinateMap d q (c + s • v)) ![0, 0])))
      =ᶠ[nhds 0]
    fun s ↦ restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourIntrinsicStateOfPhaseExternal
        (restartFourPhaseCoordinateMap d q
          (restartFourPhaseSuccessorState d q
            (restartFourPhaseSuccessorState d q (c + s • v)))) ![0, 0]) := by
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c + s • v
  let phaseIn : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    restartFourPhaseCoordinateMap d q (line s)
  let rawIn : ℝ → RestartFourState := fun s ↦
    restartFourIntrinsicStateOfPhaseExternal (phaseIn s) ![0, 0]
  let scalarIn : ℝ → RestartFourState := fun s ↦
    restartFourCurrentIntrinsicRawToScalarState d q (rawIn s)
  have hinv : ∀ᶠ s in nhds (0 : ℝ),
      restartFourCurrentPhaseCoordinateInverse hd q (phaseIn s) = line s := by
    simpa only [line, phaseIn] using
      restartFourCurrentPhaseCoordinateInverse_eventually_leftInv_line_general
        hd hsource v
  filter_upwards [hinv] with s hs
  have hprojection : restartFourCurrentZeroExternalProjection
      (q, scalarIn s) = (q, scalarIn s) := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [restartFourCurrentZeroExternalProjection, scalarIn, rawIn,
          restartFourCurrentIntrinsicRawToScalarState,
          restartFourIntrinsicStateOfPhaseExternal]
  change restartFourCurrentZeroExternalTwoStepRestriction hd
      (q, scalarIn s) = _
  rw [restartFourCurrentZeroExternalTwoStepRestriction, hprojection]
  unfold restartFourCurrentIntrinsicTwoStepScalarReturn
  rw [restartFourCurrentIntrinsicScalarToRawState_rawToScalarState]
  unfold restartFourCurrentIntrinsicTwoStepPhaseReturn
  simp only [Prod.fst]
  rw [restartFourIntrinsicPhaseState_stateOfPhaseExternal]
  change restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourIntrinsicStateOfPhaseExternal
        (restartFourPhaseCoordinateMap d q
          (restartFourPhaseSuccessorState d q
            (restartFourPhaseSuccessorState d q
              (restartFourCurrentPhaseCoordinateInverse hd q (phaseIn s)))))
        ![0, 0]) = _
  rw [hs]

set_option maxHeartbeats 8000000 in
/-- At an arbitrary zero-normal coefficient point in the selected current
chart, the zero-external scalar return has identity normal column in all
four non-root phase coordinates. -/
theorem restartFourCurrentZeroExternalReturnRestriction_fderiv_normal_of_generalCoefficient
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {c v : RestartFourPhaseCoefficientState}
    (hroot_ne : ∀ i : Fin 6,
      restartFourCoreRoot d d.qStar i ≠ c.1)
    (hopen : ∀ᶠ qc in nhds (d.qStar, c),
      RestartFourPhaseOpenTripleData d qc)
    (hsource : (d.qStar, c) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (hzero : (restartFourPhaseCoordinateMap d d.qStar c).2 0 = 0)
    (hv : (fderiv ℝ (restartFourPhaseCoordinateMap d d.qStar) c) v =
      (0, ![(1 : ℝ), 0, 0, 0]))
    (hreturnDiff : DifferentiableAt ℝ
      (restartFourCurrentZeroExternalReturnRestriction hd)
      (d.qStar,
        restartFourCurrentIntrinsicRawToScalarState d d.qStar
          (restartFourIntrinsicStateOfPhaseExternal
            (restartFourPhaseCoordinateMap d d.qStar c) ![0, 0])))
    (hactual : restartFourCurrentZeroExternalReturnRestriction hd =ᶠ[
      nhds (d.qStar,
        restartFourCurrentIntrinsicRawToScalarState d d.qStar
          (restartFourIntrinsicStateOfPhaseExternal
            (restartFourPhaseCoordinateMap d d.qStar c) ![0, 0]))]
      restartFourCurrentZeroExternalTwoStepRestriction hd) :
    let C₀ := restartFourGeneralFactorC d d.qStar c
    let k := 2 * (restartFourDelta d d.qStar).eval c.1 / C₀
    (fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
      (d.qStar,
        restartFourCurrentIntrinsicRawToScalarState d d.qStar
          (restartFourIntrinsicStateOfPhaseExternal
            (restartFourPhaseCoordinateMap d d.qStar c) ![0, 0])))
        (0, ![0, 1, 0, 0, 0, 0, 0]) =
      ![k, 1, 0, 0, 0, 0, 0] := by
  dsimp only
  let q := d.qStar
  let phi := restartFourPhaseCoordinateMap d q
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c + s • v
  let phaseIn : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    phi (line s)
  let rawIn : ℝ → RestartFourState := fun s ↦
    restartFourIntrinsicStateOfPhaseExternal (phaseIn s) ![0, 0]
  let scalarIn : ℝ → RestartFourState := fun s ↦
    restartFourCurrentIntrinsicRawToScalarState d q (rawIn s)
  let parameterCurve : ℝ → RestartFourParameterState := fun s ↦
    (q, scalarIn s)
  let phaseOut : ℝ → RestartFourPhaseCoefficientState :=
    phi ∘ fun s : ℝ ↦ restartFourPhaseSuccessorState d q
      (restartFourPhaseSuccessorState d q (line s))
  let outputCurve : ℝ → RestartFourState := fun s ↦
    restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourIntrinsicStateOfPhaseExternal (phaseOut s) ![0, 0])
  let base : RestartFourParameterState :=
    (q, restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourIntrinsicStateOfPhaseExternal (phi c) ![0, 0]))
  let direction : RestartFourParameterState :=
    (0, ![0, 1, 0, 0, 0, 0, 0])
  let C₀ := restartFourGeneralFactorC d q c
  let k := 2 * (restartFourDelta d q).eval c.1 / C₀
  let returned : RestartFourState := ![k, 1, 0, 0, 0, 0, 0]
  have htriple := hopen.self_of_nhds
  have hfixed : RestartFourPhaseFixedSheetRegularData d (q, c) := by
    exact restartFourPhaseFixedSheetRegularData_of_openNonzero
      hd htriple.parameter_mem htriple.first htriple.second
        htriple.returned (by simpa only [q, phi] using hzero)
  have hroot (i : Fin 6) :
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q := by
    simpa only [q] using restartFourCoreRoot_analyticAt_of_certificate hd i
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c
  have hlineZero : line 0 = c := by simp [line]
  have hphiAnalytic : AnalyticAt ℝ phi c := by
    simpa only [phi] using
      restartFourPhaseCoordinateMap_analyticAt_of_stepRegular
        hroot hfixed.regular.first.core_injective hfixed.regular.first
  have hphaseRaw : HasDerivAt phaseIn
      ((fderiv ℝ phi c) v) 0 := by
    change HasDerivAt (phi ∘ line) ((fderiv ℝ phi c) v) 0
    exact hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hlineZero.symm
  have hphaseIn : HasDerivAt phaseIn (0, ![1, 0, 0, 0]) 0 :=
    hphaseRaw.congr_deriv (by simpa only [phi, q] using hv)
  have hrawIn : HasDerivAt rawIn ![0, 1, 0, 0, 0, 0, 0] 0 := by
    have ht := hasDerivAt_restartFourIntrinsicStateOfPhaseExternal_zero
      hphaseIn rfl
    apply ht.congr_deriv
    funext i
    fin_cases i <;> simp
  have hscalarIn : HasDerivAt scalarIn
      ![0, 1, 0, 0, 0, 0, 0] 0 := by
    simpa only [scalarIn, rawIn] using
      hasDerivAt_restartFourCurrentIntrinsicRawToScalarState
        (d := d) (q := q) hrawIn rfl
  have hparameter : HasDerivAt parameterCurve direction 0 := by
    have hconst : HasDerivAt (fun _ : ℝ ↦ q) 0 0 :=
      hasDerivAt_const 0 q
    simpa only [parameterCurve, direction] using hconst.prodMk hscalarIn
  have hparameterZero : parameterCurve 0 = base := by
    simp [parameterCurve, scalarIn, rawIn, phaseIn, line, base]
  have hphaseOut : HasDerivAt phaseOut
      (k, ![(1 : ℝ), 0, 0, 0]) 0 := by
    simpa only [phaseOut, line, phi, q, k, C₀, mul_one] using
      hasDerivAt_restartFourGeneralPureNormal_twoSuccessorPhase
        hd hroot hroot_ne hopen hzero hv
  have hrawOut : HasDerivAt
      (fun s ↦ restartFourIntrinsicStateOfPhaseExternal
        (phaseOut s) ![0, 0]) returned 0 := by
    have ht := hasDerivAt_restartFourIntrinsicStateOfPhaseExternal_zero
      hphaseOut rfl
    apply ht.congr_deriv
    funext i
    fin_cases i <;> simp [returned]
  have houtput : HasDerivAt outputCurve returned 0 := by
    simpa only [outputCurve] using
      hasDerivAt_restartFourCurrentIntrinsicRawToScalarState
        (d := d) (q := q) hrawOut rfl
  have hparameterTendsto : Tendsto parameterCurve (nhds 0) (nhds base) := by
    simpa only [hparameterZero] using hparameter.continuousAt.tendsto
  have hactualLine :
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterCurve s)) =ᶠ[nhds 0]
      fun s ↦ restartFourCurrentZeroExternalTwoStepRestriction hd
        (parameterCurve s) := by
    have ht := hparameterTendsto.eventually hactual
    exact ht
  have htwoStepOutput :
      (fun s ↦ restartFourCurrentZeroExternalTwoStepRestriction hd
        (parameterCurve s)) =ᶠ[nhds 0] outputCurve := by
    simpa only [parameterCurve, scalarIn, rawIn, phaseIn, line,
      outputCurve, phaseOut, phi, q, Function.comp_apply] using
      restartFourCurrentZeroExternalTwoStepRestriction_line_eventuallyEq_general
        hd hsource v
  have hactualOutput :
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterCurve s)) =ᶠ[nhds 0] outputCurve :=
    hactualLine.trans htwoStepOutput
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterCurve s))
      ((fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd) base)
        direction) 0 := by
    have hreturnDiff' : DifferentiableAt ℝ
        (restartFourCurrentZeroExternalReturnRestriction hd) base := by
      simpa only [base, q] using hreturnDiff
    exact hreturnDiff'.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hparameter hparameterZero.symm
  have hreturned : HasDerivAt
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterCurve s)) returned 0 :=
    houtput.congr_of_eventuallyEq hactualOutput
  have hu := hchain.unique hreturned
  simpa only [base, direction, returned, q, k, C₀] using hu

/-- At every nearby target point where the selected inverse is analytic,
the fixed-parameter phase-coordinate derivative is surjective. -/
theorem restartFourPhaseCoordinateMap_fderiv_surjective_of_inverse
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} {y t : RestartFourPhaseCoefficientState}
    (hy : (q, y) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).target)
    (hinverse : AnalyticAt ℝ
      (fun qy : ℝ × RestartFourPhaseCoefficientState ↦
        restartFourCurrentPhaseCoordinateInverse hd qy.1 qy.2) (q, y))
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hstep : RestartFourPhaseStepRegular d q
      (restartFourCurrentPhaseCoordinateInverse hd q y)) :
    ∃ v : RestartFourPhaseCoefficientState,
      (fderiv ℝ (restartFourPhaseCoordinateMap d q)
        (restartFourCurrentPhaseCoordinateInverse hd q y)) v = t := by
  let c := restartFourCurrentPhaseCoordinateInverse hd q y
  let phi := restartFourPhaseCoordinateMap d q
  let psi : RestartFourPhaseCoefficientState →
      RestartFourPhaseCoefficientState := fun z ↦
    restartFourCurrentPhaseCoordinateInverse hd q z
  let phaseLine : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    y + s • t
  let coeffLine : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    psi (phaseLine s)
  let v := (fderiv ℝ psi y) t
  have hpsi : AnalyticAt ℝ psi y := by
    let insert : RestartFourPhaseCoefficientState →
        ℝ × RestartFourPhaseCoefficientState := fun z ↦ (q, z)
    have hinsert : AnalyticAt ℝ insert y := analyticAt_const.prod analyticAt_id
    change AnalyticAt ℝ
      ((fun qy : ℝ × RestartFourPhaseCoefficientState ↦
        restartFourCurrentPhaseCoordinateInverse hd qy.1 qy.2) ∘ insert) y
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
      restartFourPhaseCoordinateMap_analyticAt_of_stepRegular
        hroot hstep.core_injective hstep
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
        (restartFourPhaseCoordinateJointHomeomorph hd).target :=
    hjointLine.eventually
      ((restartFourPhaseCoordinateJointHomeomorph hd).open_target.mem_nhds hy)
  have eright : (phi ∘ coeffLine) =ᶠ[nhds 0] phaseLine := by
    filter_upwards [etarget] with s hs
    simpa only [Function.comp_apply, phi, coeffLine, psi] using
      restartFourCurrentPhaseCoordinateInverse_right_inv hd hs
  have hrightDeriv : HasDerivAt (phi ∘ coeffLine) t 0 :=
    hphaseLine.congr_of_eventuallyEq eright
  refine ⟨v, ?_⟩
  simpa only [phi, c] using hcomposed.unique hrightDeriv

/-- A pure-normal column for the zero-external scalar return yields the
zero normal column for the four-component core increment. -/
theorem restartFourCurrentCoreIncrement_fderiv_normal_eq_zero_of_returnColumn
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {x : RestartFourCoreDisplacement} {k : ℝ}
    (hreturnDiff : DifferentiableAt ℝ
      (restartFourCurrentZeroExternalReturnRestriction hd)
      (d.qStar, restartFourCurrentMultiplierCoreState d x))
    (hcolumn :
      (fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
        (d.qStar, restartFourCurrentMultiplierCoreState d x))
          (0, ![0, 1, 0, 0, 0, 0, 0]) =
        ![k, 1, 0, 0, 0, 0, 0])
    (hincrementDiff : DifferentiableAt ℝ
      (restartFourCurrentCoreIncrement d hd) x) :
    (fderiv ℝ (restartFourCurrentCoreIncrement d hd) x)
        restartFourCurrentCoreNormalBasis = 0 := by
  let e := restartFourCurrentCoreNormalBasis
  let coreLine : ℝ → RestartFourCoreDisplacement := fun s ↦ x + s • e
  let stateDirection : RestartFourState := ![0, 1, 0, 0, 0, 0, 0]
  let direction : RestartFourParameterState := (0, stateDirection)
  let returned : RestartFourState := ![k, 1, 0, 0, 0, 0, 0]
  let stateLine : ℝ → RestartFourState := fun s ↦
    restartFourCurrentMultiplierCoreState d (coreLine s)
  let parameterLine : ℝ → RestartFourParameterState := fun s ↦
    (d.qStar, stateLine s)
  have hcoreLine : HasDerivAt coreLine e 0 := by
    simpa [coreLine] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const e).const_add x
  have hcoreLineZero : coreLine 0 = x := by simp [coreLine]
  have hstateEq : stateLine = fun s ↦
      restartFourCurrentMultiplierCoreState d x + s • stateDirection := by
    funext s i
    fin_cases i <;>
      simp [stateLine, coreLine, stateDirection,
        restartFourCurrentMultiplierCoreState,
        e, restartFourCurrentCoreNormalBasis,
        Matrix.cons_val_zero, Matrix.cons_val_succ,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
  have hstateLine : HasDerivAt stateLine stateDirection 0 := by
    rw [hstateEq]
    simpa using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const stateDirection
        ).const_add (restartFourCurrentMultiplierCoreState d x)
  have hstateLineZero : stateLine 0 =
      restartFourCurrentMultiplierCoreState d x := by
    rw [hstateEq]
    simp
  have hparameterLine : HasDerivAt parameterLine direction 0 := by
    have hconst : HasDerivAt (fun _ : ℝ ↦ d.qStar) 0 0 :=
      hasDerivAt_const 0 d.qStar
    simpa only [parameterLine, direction] using hconst.prodMk hstateLine
  have hparameterLineZero : parameterLine 0 =
      (d.qStar, restartFourCurrentMultiplierCoreState d x) := by
    simp only [parameterLine, hstateLineZero]
  have hreturnCurve : HasDerivAt
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterLine s)) returned 0 := by
    change HasDerivAt
      (restartFourCurrentZeroExternalReturnRestriction hd ∘ parameterLine)
      returned 0
    have ht := hreturnDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hparameterLine hparameterLineZero.symm
    rw [hcolumn] at ht
    simpa only [direction, returned, stateDirection] using ht
  have hprojection (s : ℝ) : restartFourCurrentZeroExternalProjection
      (parameterLine s) = parameterLine s := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [restartFourCurrentZeroExternalProjection, parameterLine,
          stateLine, restartFourCurrentMultiplierCoreState]
  have hreturnEq :
      (fun s ↦ restartFourCurrentCoreReturn d hd (coreLine s)) =
        fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
          (parameterLine s) := by
    funext s
    unfold restartFourCurrentCoreReturn
      restartFourCurrentZeroExternalReturnRestriction
    rw [hprojection]
  have hcoreReturn : HasDerivAt
      (fun s ↦ restartFourCurrentCoreReturn d hd (coreLine s)) returned 0 := by
    rw [hreturnEq]
    exact hreturnCurve
  have hincrementCurve : HasDerivAt
      (fun s ↦ restartFourCurrentCoreIncrement d hd (coreLine s))
      (0 : RestartFourCoreIncrement) 0 := by
    apply hasDerivAt_pi.2
    intro i
    have hret (j : Fin 7) : HasDerivAt
        (fun s ↦ restartFourCurrentCoreReturn d hd (coreLine s) j)
        (returned j) 0 := by
      exact hasDerivAt_pi.1 hcoreReturn j
    have hxcoord (j : Fin 4) : HasDerivAt
        (fun s ↦ coreLine s j) (e j) 0 := by
      exact hasDerivAt_pi.1 hcoreLine j
    fin_cases i
    · change HasDerivAt
        ((fun s ↦ restartFourCurrentCoreReturn d hd (coreLine s) 1) -
          fun s ↦ coreLine s 0) 0 0
      simpa [returned, e, restartFourCurrentCoreNormalBasis,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead,
        Matrix.vecTail] using (hret 1).sub (hxcoord 0)
    · have ht := (hret 2).sub
          ((hasDerivAt_const (x := (0 : ℝ))
            (restartFourCriticalB d d.qStar 0)).add (hxcoord 1))
      change HasDerivAt
        ((fun s ↦ restartFourCurrentCoreReturn d hd (coreLine s) 2) -
          ((fun _ : ℝ ↦ restartFourCriticalB d d.qStar 0) +
            fun s ↦ coreLine s 1)) 0 0
      simpa [returned, e, restartFourCurrentCoreNormalBasis,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail] using ht
    · have ht := (hret 3).sub
          ((hasDerivAt_const (x := (0 : ℝ))
            (restartFourCriticalB d d.qStar 1)).add (hxcoord 2))
      change HasDerivAt
        ((fun s ↦ restartFourCurrentCoreReturn d hd (coreLine s) 3) -
          ((fun _ : ℝ ↦ restartFourCriticalB d d.qStar 1) +
            fun s ↦ coreLine s 2)) 0 0
      simpa [returned, e, restartFourCurrentCoreNormalBasis,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] using ht
    · have ht := (hret 4).sub
          ((hasDerivAt_const (x := (0 : ℝ))
            (restartFourCriticalB d d.qStar 2)).add (hxcoord 3))
      change HasDerivAt
        ((fun s ↦ restartFourCurrentCoreReturn d hd (coreLine s) 4) -
          ((fun _ : ℝ ↦ restartFourCriticalB d d.qStar 2) +
            fun s ↦ coreLine s 3)) 0 0
      simpa [returned, e, restartFourCurrentCoreNormalBasis,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] using ht
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentCoreIncrement d hd (coreLine s))
      ((fderiv ℝ (restartFourCurrentCoreIncrement d hd) x) e) 0 :=
    hincrementDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcoreLine hcoreLineZero.symm
  simpa only [e] using hchain.unique hincrementCurve

/-- Repacking the phase coordinates selected by the current inverse recovers
the original zero-external multiplier-core state. -/
theorem restartFourCurrentMultiplierCoreState_reconstruct_of_target
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {x : RestartFourCoreDisplacement}
    (htarget : restartFourCurrentIntrinsicScalarPhaseJoint d
        (d.qStar, restartFourCurrentMultiplierCoreState d x) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).target) :
    let y := (restartFourCurrentIntrinsicScalarPhaseJoint d
      (d.qStar, restartFourCurrentMultiplierCoreState d x)).2
    let c := restartFourCurrentPhaseCoordinateInverse hd d.qStar y
    restartFourCurrentIntrinsicRawToScalarState d d.qStar
        (restartFourIntrinsicStateOfPhaseExternal
          (restartFourPhaseCoordinateMap d d.qStar c) ![0, 0]) =
      restartFourCurrentMultiplierCoreState d x := by
  dsimp only
  have hright : restartFourPhaseCoordinateMap d d.qStar
      (restartFourCurrentPhaseCoordinateInverse hd d.qStar
        (restartFourCurrentIntrinsicScalarPhaseJoint d
          (d.qStar, restartFourCurrentMultiplierCoreState d x)).2) =
      (restartFourCurrentIntrinsicScalarPhaseJoint d
        (d.qStar, restartFourCurrentMultiplierCoreState d x)).2 :=
    restartFourCurrentPhaseCoordinateInverse_right_inv hd htarget
  rw [hright]
  funext i
  fin_cases i <;>
    simp [restartFourCurrentIntrinsicScalarPhaseJoint,
      restartFourIntrinsicPhaseState,
      restartFourIntrinsicStateOfPhaseExternal,
      restartFourCurrentIntrinsicScalarToRawState,
      restartFourCurrentIntrinsicRawToScalarState,
      restartFourCurrentMultiplierCoreState] <;>
    ring

/-- The coefficient recovered from a multiplier-core point retains the fixed
recovery root and displays the prescribed scalar normal coordinate. -/
theorem restartFourCurrentMultiplierCoreState_inverse_root_normal
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {x : RestartFourCoreDisplacement}
    (htarget : restartFourCurrentIntrinsicScalarPhaseJoint d
        (d.qStar, restartFourCurrentMultiplierCoreState d x) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).target) :
    let y := (restartFourCurrentIntrinsicScalarPhaseJoint d
      (d.qStar, restartFourCurrentMultiplierCoreState d x)).2
    let c := restartFourCurrentPhaseCoordinateInverse hd d.qStar y
    c.1 = d.alpha d.qStar ∧
      (restartFourPhaseCoordinateMap d d.qStar c).2 0 = x 0 := by
  dsimp only
  have hright : restartFourPhaseCoordinateMap d d.qStar
      (restartFourCurrentPhaseCoordinateInverse hd d.qStar
        (restartFourCurrentIntrinsicScalarPhaseJoint d
          (d.qStar, restartFourCurrentMultiplierCoreState d x)).2) =
      (restartFourCurrentIntrinsicScalarPhaseJoint d
        (d.qStar, restartFourCurrentMultiplierCoreState d x)).2 :=
    restartFourCurrentPhaseCoordinateInverse_right_inv hd htarget
  constructor
  · have h := congrArg Prod.fst hright
    simpa [restartFourCurrentIntrinsicScalarPhaseJoint,
      restartFourPhaseCoordinateMap,
      restartFourIntrinsicPhaseState,
      restartFourCurrentIntrinsicScalarToRawState,
      restartFourCurrentMultiplierCoreState] using h
  · have h := congrArg (fun y : RestartFourPhaseCoefficientState ↦ y.2 0)
      hright
    simpa [restartFourCurrentIntrinsicScalarPhaseJoint,
      restartFourIntrinsicPhaseState,
      restartFourCurrentIntrinsicScalarToRawState,
      restartFourCurrentMultiplierCoreState] using h

set_option maxHeartbeats 8000000 in
/-- The current core increment has zero normal column at every sufficiently
nearby point of the full fixed sheet `U = 0`, with the three tangent
coefficients free. -/
theorem restartFourCurrentCoreNormalColumnStable_of_generalFixedSheet
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    RestartFourCurrentCoreNormalColumnStable d hd := by
  let state : RestartFourCoreDisplacement → RestartFourParameterState :=
    fun x ↦ (d.qStar, restartFourCurrentMultiplierCoreState d x)
  let phase : RestartFourCoreDisplacement →
      ℝ × RestartFourPhaseCoefficientState :=
    restartFourCurrentIntrinsicScalarPhaseJoint d ∘ state
  let coeff : RestartFourCoreDisplacement →
      RestartFourParameterCoefficientState :=
    restartFourCurrentIntrinsicScalarToCoefficientJoint hd ∘ state
  have hstate : AnalyticAt ℝ state (0 : RestartFourCoreDisplacement) := by
    change AnalyticAt ℝ
      (fun x : RestartFourCoreDisplacement ↦
        (d.qStar, restartFourCurrentMultiplierCoreState d x)) 0
    exact analyticAt_const.prod
      (restartFourCurrentMultiplierCoreState_analyticAt d)
  have hstateZero : state 0 =
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
    simp [state]
  have hstateTendsto : Tendsto state (nhds 0)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    simpa only [hstateZero] using hstate.continuousAt.tendsto
  have hphase : AnalyticAt ℝ phase (0 : RestartFourCoreDisplacement) := by
    change AnalyticAt ℝ
      (restartFourCurrentIntrinsicScalarPhaseJoint d ∘ state) 0
    exact (restartFourCurrentIntrinsicScalarPhaseJoint_analyticAt hd).comp_of_eq
      hstate hstateZero
  have hphaseZero : phase 0 = restartFourPhaseCoordinateJointMap d
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
    change restartFourCurrentIntrinsicScalarPhaseJoint d (state 0) = _
    rw [hstateZero]
    exact restartFourCurrentIntrinsicScalarPhaseJoint_base hd
  have hphaseTendsto : Tendsto phase (nhds 0)
      (nhds (restartFourPhaseCoordinateJointMap d
        (d.qStar,
          restartFourPhaseCoefficientBase (d.alpha d.qStar)))) := by
    simpa only [hphaseZero] using hphase.continuousAt.tendsto
  have hcoeff : AnalyticAt ℝ coeff (0 : RestartFourCoreDisplacement) := by
    change AnalyticAt ℝ
      (restartFourCurrentIntrinsicScalarToCoefficientJoint hd ∘ state) 0
    exact
      (restartFourCurrentIntrinsicScalarToCoefficientJoint_analyticAt hd
        ).comp_of_eq hstate hstateZero
  have hcoeffZero : coeff 0 =
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
    change restartFourCurrentIntrinsicScalarToCoefficientJoint hd (state 0) = _
    rw [hstateZero]
    exact restartFourCurrentIntrinsicScalarToCoefficientJoint_base hd
  have hcoeffTendsto : Tendsto coeff (nhds 0)
      (nhds (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar))) := by
    simpa only [hcoeffZero] using hcoeff.continuousAt.tendsto
  have etarget : ∀ᶠ x in nhds (0 : RestartFourCoreDisplacement),
      restartFourCurrentIntrinsicScalarPhaseJoint d (state x) ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).target :=
    hstateTendsto.eventually
      (restartFourCurrentIntrinsicScalarPhaseJoint_eventually_mem_target hd)
  have esource : ∀ᶠ x in nhds (0 : RestartFourCoreDisplacement),
      coeff x ∈ (restartFourPhaseCoordinateJointHomeomorph hd).source :=
    hcoeffTendsto.eventually
      ((restartFourPhaseCoordinateJointHomeomorph hd).open_source.mem_nhds
        (restartFourPhaseCoordinateJointBase_mem_source hd))
  have eopen : ∀ᶠ x in nhds (0 : RestartFourCoreDisplacement),
      ∀ᶠ qc in nhds (coeff x), RestartFourPhaseOpenTripleData d qc :=
    hcoeffTendsto.eventually
      (restartFourPhaseOpenTripleData_eventually hd).eventually_nhds
  have einverse : ∀ᶠ x in nhds (0 : RestartFourCoreDisplacement),
      AnalyticAt ℝ
        (fun qy : ℝ × RestartFourPhaseCoefficientState ↦
          restartFourCurrentPhaseCoordinateInverse hd qy.1 qy.2)
        (phase x) :=
    hphaseTendsto.eventually
      (restartFourCurrentPhaseCoordinateInverse_joint_analyticAt_base hd
        ).eventually_analyticAt
  have ereturnDiff : ∀ᶠ x in nhds (0 : RestartFourCoreDisplacement),
      DifferentiableAt ℝ
        (restartFourCurrentZeroExternalReturnRestriction hd) (state x) :=
    (hstateTendsto.eventually
      (restartFourCurrentZeroExternalReturnRestriction_analyticAt hd
        ).eventually_analyticAt).mono fun _ h ↦ h.differentiableAt
  have eactual : ∀ᶠ x in nhds (0 : RestartFourCoreDisplacement),
      restartFourCurrentZeroExternalReturnRestriction hd =ᶠ[nhds (state x)]
        restartFourCurrentZeroExternalTwoStepRestriction hd :=
    hstateTendsto.eventually
      (restartFourCurrentZeroExternalReturnRestriction_eventuallyEq_twoStep hd
        ).eventually_nhds
  have eincrementDiff : ∀ᶠ x in nhds (0 : RestartFourCoreDisplacement),
      DifferentiableAt ℝ (restartFourCurrentCoreIncrement d hd) x :=
    (restartFourCurrentCoreIncrement_analyticAt hd).eventually_analyticAt.mono
      fun _ h ↦ h.differentiableAt
  change ∀ᶠ x in nhds (0 : RestartFourCoreDisplacement), _
  filter_upwards [etarget, esource, eopen, einverse, ereturnDiff,
    eactual, eincrementDiff] with
      x htarget hsource hopen hinverse hreturnDiff hactual hincrementDiff
  intro hx
  let y := (restartFourCurrentIntrinsicScalarPhaseJoint d (state x)).2
  let c := restartFourCurrentPhaseCoordinateInverse hd d.qStar y
  have htarget' : (d.qStar, y) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).target := by
    simpa only [phase, state, Function.comp_apply,
      restartFourCurrentIntrinsicScalarPhaseJoint, y] using htarget
  have hsource' : (d.qStar, c) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source := by
    simpa only [coeff, state, phase, Function.comp_apply,
      restartFourCurrentIntrinsicScalarToCoefficientJoint,
      restartFourCurrentIntrinsicScalarPhaseJoint, y, c] using hsource
  have hopen' : ∀ᶠ qc in nhds (d.qStar, c),
      RestartFourPhaseOpenTripleData d qc := by
    simpa only [coeff, state, phase, Function.comp_apply,
      restartFourCurrentIntrinsicScalarToCoefficientJoint,
      restartFourCurrentIntrinsicScalarPhaseJoint, y, c] using hopen
  have hinverse' : AnalyticAt ℝ
      (fun qy : ℝ × RestartFourPhaseCoefficientState ↦
        restartFourCurrentPhaseCoordinateInverse hd qy.1 qy.2)
      (d.qStar, y) := by
    simpa only [phase, state, Function.comp_apply,
      restartFourCurrentIntrinsicScalarPhaseJoint, y] using hinverse
  have hrootNormal : c.1 = d.alpha d.qStar ∧
      (restartFourPhaseCoordinateMap d d.qStar c).2 0 = x 0 := by
    simpa only [state, y, c] using
      (restartFourCurrentMultiplierCoreState_inverse_root_normal
        hd htarget)
  have hzero : (restartFourPhaseCoordinateMap d d.qStar c).2 0 = 0 :=
    hrootNormal.2.trans hx
  have hroot_ne : ∀ i : Fin 6,
      restartFourCoreRoot d d.qStar i ≠ c.1 := by
    intro i
    rw [hrootNormal.1]
    exact restartFourCoreRoot_ne_alpha_of_certificate
      hd hd.2.2.2.2.2.2.1 i
  have htriple : RestartFourPhaseOpenTripleData d (d.qStar, c) :=
    hopen'.self_of_nhds
  have hfixed : RestartFourPhaseFixedSheetRegularData d (d.qStar, c) :=
    restartFourPhaseFixedSheetRegularData_of_openNonzero hd
      htriple.parameter_mem htriple.first htriple.second htriple.returned hzero
  have hroot (i : Fin 6) : AnalyticAt ℝ
      (fun q' ↦ restartFourCoreRoot d q' i) d.qStar :=
    restartFourCoreRoot_analyticAt_of_certificate hd i
  obtain ⟨v, hv⟩ :=
    restartFourPhaseCoordinateMap_fderiv_surjective_of_inverse
      hd htarget' hinverse' hroot hfixed.regular.first
        (t := (0, ![(1 : ℝ), 0, 0, 0]))
  have hreconstruct :
      restartFourCurrentIntrinsicRawToScalarState d d.qStar
          (restartFourIntrinsicStateOfPhaseExternal
            (restartFourPhaseCoordinateMap d d.qStar c) ![0, 0]) =
        restartFourCurrentMultiplierCoreState d x := by
    simpa only [state, y, c] using
      (restartFourCurrentMultiplierCoreState_reconstruct_of_target hd htarget)
  have hreturnDiff' : DifferentiableAt ℝ
      (restartFourCurrentZeroExternalReturnRestriction hd)
      (d.qStar,
        restartFourCurrentIntrinsicRawToScalarState d d.qStar
          (restartFourIntrinsicStateOfPhaseExternal
            (restartFourPhaseCoordinateMap d d.qStar c) ![0, 0])) := by
    rw [hreconstruct]
    simpa only [state] using hreturnDiff
  have hactual' : restartFourCurrentZeroExternalReturnRestriction hd =ᶠ[
      nhds (d.qStar,
        restartFourCurrentIntrinsicRawToScalarState d d.qStar
          (restartFourIntrinsicStateOfPhaseExternal
            (restartFourPhaseCoordinateMap d d.qStar c) ![0, 0]))]
      restartFourCurrentZeroExternalTwoStepRestriction hd := by
    rw [hreconstruct]
    simpa only [state] using hactual
  have hcolumn :=
    restartFourCurrentZeroExternalReturnRestriction_fderiv_normal_of_generalCoefficient
      hd hroot_ne hopen' hsource' hzero hv hreturnDiff' hactual'
  dsimp only at hcolumn
  rw [hreconstruct] at hcolumn
  exact restartFourCurrentCoreIncrement_fderiv_normal_eq_zero_of_returnColumn
    hd hreturnDiff hcolumn hincrementDiff

/-- The fixed-sheet column identity closes the complete
cubic core remainder used by the rescaled return. -/
theorem restartFourCurrentCoreIncrement_sub_retained_isBigO_cubic_of_generalFixedSheet
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    (fun x : RestartFourCoreDisplacement ↦
      restartFourCurrentCoreIncrement d hd x -
        x 0 ^ 2 •
          ![restartFourCurrentActualBeta d hd
              (d.qStar, d.alpha d.qStar),
            restartFourCurrentActualQTwo d hd
              (d.qStar, d.alpha d.qStar) 0,
            restartFourCurrentActualQTwo d hd
              (d.qStar, d.alpha d.qStar) 1,
            restartFourCurrentActualQTwo d hd
              (d.qStar, d.alpha d.qStar) 2]) =O[nhds 0]
      (fun x : RestartFourCoreDisplacement ↦ ‖x‖ ^ 3) :=
  restartFourCurrentCoreIncrement_sub_retained_isBigO_cubic_of_columnStable
    hd (restartFourCurrentCoreNormalColumnStable_of_generalFixedSheet hd)

end

end ProofProject
