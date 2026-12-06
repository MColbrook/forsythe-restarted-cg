module

public import ProofProject.RestartFourCurrentDisplacedGeneralFixedSheetNormalColumn
public import ProofProject.RestartFourCurrentCoreMixedHessianFromColumn

@[expose] public section


/-!
# Moving-sheet core Taylor data for the current restart-four chart

The original core Taylor modules use the single fibre `q = qStar`,
`a = alpha qStar`. selects a nearby parameter and its periodic orbit
moves the recovery coordinate. This file therefore records the same four
weight-one variables in a fibre based at an arbitrary nearby `(q,a)`.

Only definitions and the zeroth/first jets are established here. The next
module uses the arbitrary-sheet normal column to identify the full quadratic
jet uniformly along this moving fixed sheet.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourCoreIncrement" => (Fin 4 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)

/-- Insert `(U,B-Bcrit(q))` into the current scalar chart above `(q,a)`. -/
def restartFourCurrentParametricCoreState
    (d : RestartFourAlgebraicData) (qa : ℝ × ℝ)
    (x : RestartFourCoreDisplacement) : RestartFourState :=
  ![qa.2, x 0,
    restartFourCriticalB d qa.1 0 + x 1,
    restartFourCriticalB d qa.1 1 + x 2,
    restartFourCriticalB d qa.1 2 + x 3,
    0, 0]

@[simp]
theorem restartFourCurrentParametricCoreState_zero
    (d : RestartFourAlgebraicData) (qa : ℝ × ℝ) :
    restartFourCurrentParametricCoreState d qa 0 =
      restartFourAffineFixedSheetState (restartFourCriticalB d qa.1) qa.2 := by
  funext i
  fin_cases i <;>
    simp [restartFourCurrentParametricCoreState,
      restartFourAffineFixedSheetState]

/-- The zero-external current return in the fibre based at `(q,a)`. -/
def restartFourCurrentParametricCoreReturn
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (x : RestartFourCoreDisplacement) : RestartFourState :=
  restartFourCurrentZeroExternalReturnRestriction hd
    (qa.1, restartFourCurrentParametricCoreState d qa x)

/-- The four normal/tangent increments, with the fibre identity removed. -/
def restartFourCurrentParametricCoreIncrement
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (x : RestartFourCoreDisplacement) :
    RestartFourCoreIncrement :=
  let y := restartFourCurrentParametricCoreReturn d hd qa x
  ![y 1 - x 0,
    y 2 - (restartFourCriticalB d qa.1 0 + x 1),
    y 3 - (restartFourCriticalB d qa.1 1 + x 2),
    y 4 - (restartFourCriticalB d qa.1 2 + x 3)]

/-- Bundle the moving fibre base and displacement into the parameter-state
space on which the certified current return is jointly analytic. -/
def restartFourCurrentParametricCoreJointState
    (d : RestartFourAlgebraicData)
    (qax : (ℝ × ℝ) × RestartFourCoreDisplacement) :
    RestartFourParameterState :=
  (qax.1.1, restartFourCurrentParametricCoreState d qax.1 qax.2)

theorem restartFourCurrentParametricCoreJointState_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentParametricCoreJointState d)
      ((d.qStar, d.alpha d.qStar),
        (0 : RestartFourCoreDisplacement)) := by
  let p := ((d.qStar, d.alpha d.qStar),
    (0 : RestartFourCoreDisplacement))
  have hqa : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦ qax.1) p :=
    analyticAt_fst
  have hq : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦ qax.1.1) p :=
    analyticAt_fst.comp hqa
  have ha : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦ qax.1.2) p :=
    analyticAt_snd.comp hqa
  have hx (j : Fin 4) : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦ qax.2 j) p := by
    let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    exact (proj.analyticAt _).comp analyticAt_snd
  have hb (j : Fin 3) : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦
        restartFourCriticalB d qax.1.1 j) p := by
    have hout : AnalyticAt ℝ (fun q : ℝ ↦ restartFourCriticalB d q j)
        d.qStar := restartFourCriticalB_analyticAt_of_certificate hd j
    change AnalyticAt ℝ
      ((fun q : ℝ ↦ restartFourCriticalB d q j) ∘
        fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦ qax.1.1) p
    exact hout.comp
      (f := fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦ qax.1.1) hq
  apply hq.prod
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourCurrentParametricCoreJointState,
      restartFourCurrentParametricCoreState] using ha
  · simpa [restartFourCurrentParametricCoreJointState,
      restartFourCurrentParametricCoreState] using hx 0
  · exact (hb 0).add (hx 1)
  · exact (hb 1).add (hx 2)
  · exact (hb 2).add (hx 3)
  · exact analyticAt_const
  · exact analyticAt_const

@[simp]
theorem restartFourCurrentParametricCoreJointState_base
    (d : RestartFourAlgebraicData) :
    restartFourCurrentParametricCoreJointState d
        ((d.qStar, d.alpha d.qStar),
          (0 : RestartFourCoreDisplacement)) =
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;>
      simp [restartFourCurrentParametricCoreJointState,
        restartFourCurrentParametricCoreState,
        restartFourLeadingEquilibrium]

/-- Joint analyticity is retained after selecting the four moving core
increments. -/
theorem restartFourCurrentParametricCoreIncrement_joint_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦
        restartFourCurrentParametricCoreIncrement d hd qax.1 qax.2)
      ((d.qStar, d.alpha d.qStar),
        (0 : RestartFourCoreDisplacement)) := by
  let p := ((d.qStar, d.alpha d.qStar),
    (0 : RestartFourCoreDisplacement))
  have hreturn : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦
        restartFourCurrentZeroExternalReturnRestriction hd
          (restartFourCurrentParametricCoreJointState d qax)) p := by
    change AnalyticAt ℝ
      (restartFourCurrentZeroExternalReturnRestriction hd ∘
        restartFourCurrentParametricCoreJointState d) p
    exact (restartFourCurrentZeroExternalReturnRestriction_analyticAt hd
      ).comp_of_eq
        (restartFourCurrentParametricCoreJointState_analyticAt hd)
        (restartFourCurrentParametricCoreJointState_base d)
  have hout (i : Fin 7) : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦
        restartFourCurrentZeroExternalReturnRestriction hd
          (restartFourCurrentParametricCoreJointState d qax) i) p := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp hreturn
  have hq : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦ qax.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have hx (j : Fin 4) : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦ qax.2 j) p := by
    let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    exact (proj.analyticAt _).comp analyticAt_snd
  have hb (j : Fin 3) : AnalyticAt ℝ
      (fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦
        restartFourCriticalB d qax.1.1 j) p := by
    have hout : AnalyticAt ℝ (fun q : ℝ ↦ restartFourCriticalB d q j)
        d.qStar := restartFourCriticalB_analyticAt_of_certificate hd j
    change AnalyticAt ℝ
      ((fun q : ℝ ↦ restartFourCriticalB d q j) ∘
        fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦ qax.1.1) p
    exact hout.comp
      (f := fun qax : (ℝ × ℝ) × RestartFourCoreDisplacement ↦ qax.1.1) hq
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact (hout 1).sub (hx 0)
  · exact (hout 2).sub ((hb 0).add (hx 1))
  · exact (hout 3).sub ((hb 1).add (hx 2))
  · exact (hout 4).sub ((hb 2).add (hx 3))

/-- The moving affine insertion is analytic in the four fibre variables. -/
theorem restartFourCurrentParametricCoreState_analyticAt
    (d : RestartFourAlgebraicData) (qa : ℝ × ℝ)
    (x : RestartFourCoreDisplacement) :
    AnalyticAt ℝ (restartFourCurrentParametricCoreState d qa) x := by
  apply AnalyticAt.pi
  intro i
  have hcoord (j : Fin 4) : AnalyticAt ℝ
      (fun x : RestartFourCoreDisplacement ↦ x j) x := by
    exact (ContinuousLinearMap.proj (R := ℝ) j).analyticAt x
  fin_cases i
  · exact analyticAt_const
  · simpa [restartFourCurrentParametricCoreState] using hcoord 0
  · exact analyticAt_const.add (hcoord 1)
  · exact analyticAt_const.add (hcoord 2)
  · exact analyticAt_const.add (hcoord 3)
  · exact analyticAt_const
  · exact analyticAt_const

/-- Every sufficiently nearby fibre return is analytic at every sufficiently
nearby core displacement.  This nested-neighbourhood form is convenient for
both pointwise Taylor expansion and later compact uniformization. -/
theorem restartFourCurrentParametricCoreReturn_eventually_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∀ᶠ x in nhds (0 : RestartFourCoreDisplacement),
        AnalyticAt ℝ (restartFourCurrentParametricCoreReturn d hd qa) x := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let base : (ℝ × ℝ) → RestartFourParameterState :=
    fun qa ↦ (qa.1,
      restartFourAffineFixedSheetState (restartFourCriticalB d qa.1) qa.2)
  have hbase : Tendsto base (nhds p)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    change ContinuousAt (restartFourCurrentQuadraticCoefficientBase d) p
    simpa only [p, base, restartFourCurrentQuadraticCoefficientBase] using
      (restartFourCurrentQuadraticCoefficientBase_analyticAt hd).continuousAt
  have hjoint : AnalyticAt ℝ
      (restartFourCurrentZeroExternalReturnRestriction hd)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) :=
    restartFourCurrentZeroExternalReturnRestriction_analyticAt hd
  have elocal : ∀ᶠ qa in nhds p,
      AnalyticAt ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
        (base qa) := hbase.eventually hjoint.eventually_analyticAt
  filter_upwards [elocal] with qa hqa
  let fiberInsert : RestartFourCoreDisplacement → RestartFourParameterState :=
    fun x ↦ (qa.1, restartFourCurrentParametricCoreState d qa x)
  have hinsert : AnalyticAt ℝ fiberInsert
      (0 : RestartFourCoreDisplacement) :=
    analyticAt_const.prod
      (restartFourCurrentParametricCoreState_analyticAt d qa 0)
  have hinsertZero : fiberInsert 0 = base qa := by
    apply Prod.ext
    · rfl
    · exact restartFourCurrentParametricCoreState_zero d qa
  have hcomp : AnalyticAt ℝ
      (restartFourCurrentZeroExternalReturnRestriction hd ∘ fiberInsert) 0 :=
    hqa.comp_of_eq hinsert hinsertZero
  filter_upwards [hcomp.eventually_analyticAt] with x hx
  change AnalyticAt ℝ
    (restartFourCurrentParametricCoreReturn d hd qa) x
  change AnalyticAt ℝ
    (restartFourCurrentZeroExternalReturnRestriction hd ∘ fiberInsert) x at hx
  exact hx

/-- The moving four-component increment inherits the same local
analyticity. -/
theorem restartFourCurrentParametricCoreIncrement_eventually_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∀ᶠ x in nhds (0 : RestartFourCoreDisplacement),
        AnalyticAt ℝ (restartFourCurrentParametricCoreIncrement d hd qa) x := by
  filter_upwards [restartFourCurrentParametricCoreReturn_eventually_analyticAt hd]
      with qa hqa
  filter_upwards [hqa] with x hreturn
  have hout (i : Fin 7) : AnalyticAt ℝ
      (fun y ↦ restartFourCurrentParametricCoreReturn d hd qa y i) x := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp hreturn
  have hcoord (i : Fin 4) : AnalyticAt ℝ
      (fun y : RestartFourCoreDisplacement ↦ y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) i).analyticAt x
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact (hout 1).sub (hcoord 0)
  · exact (hout 2).sub (analyticAt_const.add (hcoord 1))
  · exact (hout 3).sub (analyticAt_const.add (hcoord 2))
  · exact (hout 4).sub (analyticAt_const.add (hcoord 3))

/-- Every nearby moving fibre has zero increment at its fixed-sheet base. -/
theorem restartFourCurrentParametricCoreIncrement_eventually_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      restartFourCurrentParametricCoreIncrement d hd qa 0 = 0 := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let base : (ℝ × ℝ) → RestartFourParameterState :=
    restartFourCurrentQuadraticCoefficientBase d
  have hbase : Tendsto base (nhds p)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    change ContinuousAt (restartFourCurrentQuadraticCoefficientBase d) p
    exact (restartFourCurrentQuadraticCoefficientBase_analyticAt hd).continuousAt
  have hfixed := hbase.eventually
    (restartFourCurrentCertifiedIntrinsicScalarReturn_eventually_fixedSheet hd)
  filter_upwards [hfixed] with qa hqa
  have hr := hqa (by simp [base, restartFourCurrentQuadraticCoefficientBase,
      restartFourAffineFixedSheetState])
    (by simp [base, restartFourCurrentQuadraticCoefficientBase,
      restartFourAffineFixedSheetState])
    (by simp [base, restartFourCurrentQuadraticCoefficientBase,
      restartFourAffineFixedSheetState])
  have hr' : restartFourCurrentParametricCoreReturn d hd qa 0 =
      restartFourAffineFixedSheetState (restartFourCriticalB d qa.1) qa.2 := by
    have hproj : restartFourCurrentZeroExternalProjection
        (qa.1, restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2) =
        (qa.1, restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2) := by
      apply Prod.ext
      · rfl
      · funext i
        fin_cases i <;>
          simp [restartFourCurrentZeroExternalProjection,
            restartFourAffineFixedSheetState]
    unfold restartFourCurrentParametricCoreReturn
      restartFourCurrentZeroExternalReturnRestriction
    rw [restartFourCurrentParametricCoreState_zero, hproj]
    exact hr
  unfold restartFourCurrentParametricCoreIncrement
  rw [hr']
  funext i
  fin_cases i <;> simp [restartFourAffineFixedSheetState]

/-- The identity/shear first jet leaves no linear term in the four moving
core increments. -/
theorem restartFourCurrentParametricCoreIncrement_eventually_fderiv_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∀ x : RestartFourCoreDisplacement,
        (fderiv ℝ (restartFourCurrentParametricCoreIncrement d hd qa) 0) x =
          0 := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let base : (ℝ × ℝ) → RestartFourParameterState :=
    restartFourCurrentQuadraticCoefficientBase d
  have hbase : Tendsto base (nhds p)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    change ContinuousAt (restartFourCurrentQuadraticCoefficientBase d) p
    exact (restartFourCurrentQuadraticCoefficientBase_analyticAt hd).continuousAt
  have eraw : ∀ᶠ qa in nhds p,
      AnalyticAt ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
        (base qa) :=
    hbase.eventually
      (restartFourCurrentZeroExternalReturnRestriction_analyticAt hd
        ).eventually_analyticAt
  have efiber : ∀ᶠ qa in nhds p,
      AnalyticAt ℝ (restartFourCurrentParametricCoreIncrement d hd qa) 0 :=
    (restartFourCurrentParametricCoreIncrement_eventually_analyticAt hd).mono
      fun _ h ↦ h.self_of_nhds
  have ejet := restartFourCurrentFixedSheet_fullCore_fderiv_eventually hd
  filter_upwards [eraw, efiber, ejet] with qa hraw hfiber hjet
  intro x
  let line : ℝ → RestartFourCoreDisplacement := fun s ↦ s • x
  let stateDirection : RestartFourState := ![0, x 0, x 1, x 2, x 3, 0, 0]
  let parameterDirection : RestartFourParameterState := (0, stateDirection)
  let returned : RestartFourState :=
    ![restartFourKappa d qa.1 qa.2 * x 0,
      x 0, x 1, x 2, x 3, 0, 0]
  let parameterLine : ℝ → RestartFourParameterState := fun s ↦
    (qa.1, restartFourCurrentParametricCoreState d qa (line s))
  have hline : HasDerivAt line x 0 := by
    simpa [line] using (hasDerivAt_id (x := (0 : ℝ))).smul_const x
  have hlineZero : line 0 = 0 := by simp [line]
  have hstate : HasDerivAt
      (fun s ↦ restartFourCurrentParametricCoreState d qa (line s))
      stateDirection 0 := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · simpa [line, stateDirection, restartFourCurrentParametricCoreState]
        using (hasDerivAt_const (x := (0 : ℝ)) qa.2)
    · simpa [line, stateDirection, restartFourCurrentParametricCoreState]
        using (hasDerivAt_id (x := (0 : ℝ))).mul_const (x 0)
    · simpa [line, stateDirection, restartFourCurrentParametricCoreState]
        using ((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 1)).const_add
          (restartFourCriticalB d qa.1 0)
    · simpa [line, stateDirection, restartFourCurrentParametricCoreState]
        using ((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 2)).const_add
          (restartFourCriticalB d qa.1 1)
    · simpa [line, stateDirection, restartFourCurrentParametricCoreState]
        using ((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 3)).const_add
          (restartFourCriticalB d qa.1 2)
    · simpa [line, stateDirection, restartFourCurrentParametricCoreState]
        using (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
    · simpa [line, stateDirection, restartFourCurrentParametricCoreState]
        using (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
  have hparameter : HasDerivAt parameterLine parameterDirection 0 := by
    simpa only [parameterLine, parameterDirection] using
      (hasDerivAt_const (x := (0 : ℝ)) qa.1).prodMk hstate
  have hparameterZero : parameterLine 0 = base qa := by
    simpa [parameterLine, line, base,
      restartFourCurrentQuadraticCoefficientBase] using
      congrArg (fun z ↦ (qa.1, z))
        (restartFourCurrentParametricCoreState_zero d qa)
  have hreturn : HasDerivAt
      (fun s ↦ restartFourCurrentParametricCoreReturn d hd qa (line s))
      returned 0 := by
    change HasDerivAt
      (restartFourCurrentZeroExternalReturnRestriction hd ∘ parameterLine)
      returned 0
    have ht := hraw.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hparameter hparameterZero.symm
    rw [hjet (x 0) (x 1) (x 2) (x 3)] at ht
    simpa only [parameterDirection, stateDirection, returned] using ht
  have hincrement : HasDerivAt
      (fun s ↦ restartFourCurrentParametricCoreIncrement d hd qa (line s))
      (0 : RestartFourCoreIncrement) 0 := by
    apply hasDerivAt_pi.2
    intro i
    have hret (j : Fin 7) : HasDerivAt
        (fun s ↦ restartFourCurrentParametricCoreReturn d hd qa (line s) j)
        (returned j) 0 := hasDerivAt_pi.1 hreturn j
    have hxcoord (j : Fin 4) : HasDerivAt (fun s ↦ line s j) (x j) 0 :=
      hasDerivAt_pi.1 hline j
    fin_cases i
    · change HasDerivAt
        ((fun s ↦ restartFourCurrentParametricCoreReturn d hd qa (line s) 1) -
          fun s ↦ line s 0) 0 0
      simpa [returned] using (hret 1).sub (hxcoord 0)
    · change HasDerivAt
        ((fun s ↦ restartFourCurrentParametricCoreReturn d hd qa (line s) 2) -
          ((fun _ : ℝ ↦ restartFourCriticalB d qa.1 0) +
            fun s ↦ line s 1)) 0 0
      simpa [returned] using (hret 2).sub
        ((hasDerivAt_const (x := (0 : ℝ))
          (restartFourCriticalB d qa.1 0)).add (hxcoord 1))
    · change HasDerivAt
        ((fun s ↦ restartFourCurrentParametricCoreReturn d hd qa (line s) 3) -
          ((fun _ : ℝ ↦ restartFourCriticalB d qa.1 1) +
            fun s ↦ line s 2)) 0 0
      simpa [returned] using (hret 3).sub
        ((hasDerivAt_const (x := (0 : ℝ))
          (restartFourCriticalB d qa.1 1)).add (hxcoord 2))
    · change HasDerivAt
        ((fun s ↦ restartFourCurrentParametricCoreReturn d hd qa (line s) 4) -
          ((fun _ : ℝ ↦ restartFourCriticalB d qa.1 2) +
            fun s ↦ line s 3)) 0 0
      simpa [returned] using (hret 4).sub
        ((hasDerivAt_const (x := (0 : ℝ))
          (restartFourCriticalB d qa.1 2)).add (hxcoord 3))
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentParametricCoreIncrement d hd qa (line s))
      ((fderiv ℝ (restartFourCurrentParametricCoreIncrement d hd qa) 0) x) 0 :=
    hfiber.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hlineZero.symm
  exact hchain.unique hincrement

/-- A normal column of the joint zero-external return gives a zero normal
column for the moving four-component increment. -/
theorem restartFourCurrentParametricCoreIncrement_fderiv_normal_eq_zero_of_returnColumn
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {qa : ℝ × ℝ} {x : RestartFourCoreDisplacement} {k : ℝ}
    (hreturnDiff : DifferentiableAt ℝ
      (restartFourCurrentZeroExternalReturnRestriction hd)
      (qa.1, restartFourCurrentParametricCoreState d qa x))
    (hcolumn :
      (fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
        (qa.1, restartFourCurrentParametricCoreState d qa x))
          (0, ![0, 1, 0, 0, 0, 0, 0]) =
        ![k, 1, 0, 0, 0, 0, 0])
    (hincrementDiff : DifferentiableAt ℝ
      (restartFourCurrentParametricCoreIncrement d hd qa) x) :
    (fderiv ℝ (restartFourCurrentParametricCoreIncrement d hd qa) x)
        restartFourCurrentCoreNormalBasis = 0 := by
  let e := restartFourCurrentCoreNormalBasis
  let coreLine : ℝ → RestartFourCoreDisplacement := fun s ↦ x + s • e
  let stateDirection : RestartFourState := ![0, 1, 0, 0, 0, 0, 0]
  let parameterDirection : RestartFourParameterState := (0, stateDirection)
  let returned : RestartFourState := ![k, 1, 0, 0, 0, 0, 0]
  let stateLine : ℝ → RestartFourState := fun s ↦
    restartFourCurrentParametricCoreState d qa (coreLine s)
  let parameterLine : ℝ → RestartFourParameterState := fun s ↦
    (qa.1, stateLine s)
  have hcoreLine : HasDerivAt coreLine e 0 := by
    simpa [coreLine] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const e).const_add x
  have hcoreLineZero : coreLine 0 = x := by simp [coreLine]
  have hstateLine : HasDerivAt stateLine stateDirection 0 := by
    apply hasDerivAt_pi.2
    intro i
    have hcoord (j : Fin 4) : HasDerivAt
        (fun s ↦ coreLine s j) (e j) 0 := hasDerivAt_pi.1 hcoreLine j
    fin_cases i
    · simpa [stateLine, restartFourCurrentParametricCoreState,
        stateDirection] using (hasDerivAt_const (x := (0 : ℝ)) qa.2)
    · simpa [stateLine, restartFourCurrentParametricCoreState,
        stateDirection, e, restartFourCurrentCoreNormalBasis] using hcoord 0
    · simpa [stateLine, restartFourCurrentParametricCoreState,
        stateDirection, e, restartFourCurrentCoreNormalBasis] using
          (hcoord 1).const_add (restartFourCriticalB d qa.1 0)
    · simpa [stateLine, restartFourCurrentParametricCoreState,
        stateDirection, e, restartFourCurrentCoreNormalBasis] using
          (hcoord 2).const_add (restartFourCriticalB d qa.1 1)
    · simpa [stateLine, restartFourCurrentParametricCoreState,
        stateDirection, e, restartFourCurrentCoreNormalBasis] using
          (hcoord 3).const_add (restartFourCriticalB d qa.1 2)
    · simpa [stateLine, restartFourCurrentParametricCoreState,
        stateDirection] using (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
    · simpa [stateLine, restartFourCurrentParametricCoreState,
        stateDirection] using (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
  have hstateLineZero : stateLine 0 =
      restartFourCurrentParametricCoreState d qa x := by
    simp [stateLine, coreLine]
  have hparameterLine : HasDerivAt parameterLine parameterDirection 0 := by
    simpa only [parameterLine, parameterDirection] using
      (hasDerivAt_const (x := (0 : ℝ)) qa.1).prodMk hstateLine
  have hparameterLineZero : parameterLine 0 =
      (qa.1, restartFourCurrentParametricCoreState d qa x) := by
    simp only [parameterLine, hstateLineZero]
  have hreturnCurve : HasDerivAt
      (fun s ↦ restartFourCurrentParametricCoreReturn d hd qa (coreLine s))
      returned 0 := by
    change HasDerivAt
      (restartFourCurrentZeroExternalReturnRestriction hd ∘ parameterLine)
      returned 0
    have ht := hreturnDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hparameterLine hparameterLineZero.symm
    rw [hcolumn] at ht
    simpa only [returned, parameterDirection, stateDirection] using ht
  have hincrementCurve : HasDerivAt
      (fun s ↦ restartFourCurrentParametricCoreIncrement d hd qa (coreLine s))
      (0 : RestartFourCoreIncrement) 0 := by
    apply hasDerivAt_pi.2
    intro i
    have hret (j : Fin 7) : HasDerivAt
        (fun s ↦ restartFourCurrentParametricCoreReturn d hd qa (coreLine s) j)
        (returned j) 0 := hasDerivAt_pi.1 hreturnCurve j
    have hxcoord (j : Fin 4) : HasDerivAt
        (fun s ↦ coreLine s j) (e j) 0 := hasDerivAt_pi.1 hcoreLine j
    fin_cases i
    · change HasDerivAt
        ((fun s ↦ restartFourCurrentParametricCoreReturn d hd qa (coreLine s) 1) -
          fun s ↦ coreLine s 0) 0 0
      simpa [returned, e, restartFourCurrentCoreNormalBasis] using
        (hret 1).sub (hxcoord 0)
    · change HasDerivAt
        ((fun s ↦ restartFourCurrentParametricCoreReturn d hd qa (coreLine s) 2) -
          ((fun _ : ℝ ↦ restartFourCriticalB d qa.1 0) +
            fun s ↦ coreLine s 1)) 0 0
      simpa [returned, e, restartFourCurrentCoreNormalBasis] using
        (hret 2).sub ((hasDerivAt_const (x := (0 : ℝ))
          (restartFourCriticalB d qa.1 0)).add (hxcoord 1))
    · change HasDerivAt
        ((fun s ↦ restartFourCurrentParametricCoreReturn d hd qa (coreLine s) 3) -
          ((fun _ : ℝ ↦ restartFourCriticalB d qa.1 1) +
            fun s ↦ coreLine s 2)) 0 0
      simpa [returned, e, restartFourCurrentCoreNormalBasis] using
        (hret 3).sub ((hasDerivAt_const (x := (0 : ℝ))
          (restartFourCriticalB d qa.1 1)).add (hxcoord 2))
    · change HasDerivAt
        ((fun s ↦ restartFourCurrentParametricCoreReturn d hd qa (coreLine s) 4) -
          ((fun _ : ℝ ↦ restartFourCriticalB d qa.1 2) +
            fun s ↦ coreLine s 3)) 0 0
      simpa [returned, e, restartFourCurrentCoreNormalBasis] using
        (hret 4).sub ((hasDerivAt_const (x := (0 : ℝ))
          (restartFourCriticalB d qa.1 2)).add (hxcoord 3))
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentParametricCoreIncrement d hd qa (coreLine s))
      ((fderiv ℝ (restartFourCurrentParametricCoreIncrement d hd qa) x) e) 0 :=
    hincrementDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcoreLine hcoreLineZero.symm
  simpa only [e] using hchain.unique hincrementCurve

end

end ProofProject
