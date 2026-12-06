module

public import ProofProject.RestartFourCurrentParametricJointRemainders
public import ProofProject.RestartFourCurrentParametricLogMultiplierRemainder
public import ProofProject.RestartFourCurrentParametricWeightedDivisionAt

@[expose] public section


/-!
# The joint full logarithmic external remainder

In the exact external coordinates the fixed-sheet logarithmic defect
and the named multiplier remainder occur only through their sum. That sum
is the logarithm of the actual physical multiplier with its complete
weight-one jet removed. Keeping it in this cancelled form makes its
analytic dependence on the moving `(q,a)` base visible.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter Set

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourExternalDisplacement" => (Fin 2 → ℝ)
local notation "RestartFourWeightedDisplacement" =>
  (RestartFourCoreDisplacement × RestartFourExternalDisplacement)
local notation "RestartFourParameterDisplacement" =>
  ((ℝ × ℝ) × RestartFourWeightedDisplacement)
local notation "RestartFourScaleParameter" =>
  ((ℝ × ℝ) × RestartFourWeightedDisplacement)

set_option maxHeartbeats 8000000

/-- The actual logarithmic multiplier after subtracting its complete
weight-one core jet.  This is exactly `logDefect + rL` on the positive
physical realization. -/
def restartFourCurrentPhysicalFullLogMultiplierRemainder
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (h : Fin 2)
    (w : RestartFourWeightedDisplacement) : ℝ :=
  Real.log (restartFourCurrentPhysicalExternalMultiplier d hd qa.1
      (restartFourCurrentParametricPhysicalState d qa w) h) -
    restartFourEll d qa.1 qa.2 h * w.1 0 -
    restartFourDApply d qa.1 h ![w.1 1, w.1 2, w.1 3]

/-- The cancelled full logarithmic remainder is jointly analytic in the
moving parameter, recovery coordinate, and physical displacement. -/
theorem restartFourCurrentPhysicalFullLogMultiplierRemainder_joint_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2) :
    AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourCurrentPhysicalFullLogMultiplierRemainder
          d hd qaw.1 h qaw.2)
      ((d.qStar, d.alpha d.qStar), 0) := by
  let p : RestartFourParameterDisplacement :=
    ((d.qStar, d.alpha d.qStar), 0)
  let insert : RestartFourParameterDisplacement → ℝ × RestartFourState :=
    fun qaw ↦
      (qaw.1.1, restartFourCurrentParametricPhysicalState d qaw.1 qaw.2)
  have hinsert : AnalyticAt ℝ insert p :=
    (analyticAt_fst.comp analyticAt_fst).prod
      (restartFourCurrentParametricPhysicalState_joint_analyticAt hd)
  have hinsertBase : insert p =
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [insert, p, restartFourCurrentParametricPhysicalState,
          restartFourLeadingEquilibrium, restartFourAffineFixedSheetState]
  have hactual : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourCurrentPhysicalExternalMultiplier d hd qaw.1.1
          (restartFourCurrentParametricPhysicalState d qaw.1 qaw.2) h) p := by
    change AnalyticAt ℝ
      ((fun qz : ℝ × RestartFourState ↦
        restartFourCurrentPhysicalExternalMultiplier d hd qz.1 qz.2 h) ∘
        insert) p
    exact (restartFourCurrentPhysicalExternalMultiplier_joint_analyticAt hd h
      ).comp_of_eq hinsert hinsertBase
  have hone : restartFourCurrentPhysicalExternalMultiplier d hd d.qStar
      (restartFourLeadingEquilibrium d d.qStar) h = 1 := by
    have ht :=
      (restartFourCurrentPhysicalExternalMultiplier_fixedSheet_eventually_one
        hd).self_of_nhds h
    simpa [restartFourLeadingEquilibrium,
      restartFourAffineFixedSheetState] using ht
  have hactualLog : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        Real.log (restartFourCurrentPhysicalExternalMultiplier d hd qaw.1.1
          (restartFourCurrentParametricPhysicalState d qaw.1 qaw.2) h)) p := by
    have hvalue :
        (fun qaw : RestartFourParameterDisplacement ↦
          restartFourCurrentPhysicalExternalMultiplier d hd qaw.1.1
            (restartFourCurrentParametricPhysicalState d qaw.1 qaw.2) h) p =
          1 := by
      simpa [p, restartFourCurrentParametricPhysicalState,
        restartFourLeadingEquilibrium, restartFourAffineFixedSheetState]
        using hone
    have ht := (analyticAt_log (show 0 < (1 : ℝ) by norm_num)).comp_of_eq
      hactual hvalue
    simpa only [Function.comp_def] using ht
  have hx (j : Fin 4) : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦ qaw.2.1 j) p := by
    let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    exact (proj.analyticAt _).comp (analyticAt_fst.comp analyticAt_snd)
  have hcoeff := restartFourLeadingFamilyCoefficientAnalyticity_of_certificate hd
  have hell : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourEll d qaw.1.1 qaw.1.2 h) p := by
    simpa only [Function.comp_def] using
      (hcoeff.ell h).comp_of_eq
        (f := fun qaw : RestartFourParameterDisplacement ↦ qaw.1)
        analyticAt_fst rfl
  have hdelta : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        (restartFourDelta d qaw.1.1).eval
          (restartFourExternalRoot d qaw.1.1 h)) p := by
    simpa only [Function.comp_def] using
      (hcoeff.deltaExternal h).comp_of_eq
        (f := fun qaw : RestartFourParameterDisplacement ↦ qaw.1)
        analyticAt_fst rfl
  have hroot : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourExternalRoot d qaw.1.1 h) p := by
    simpa only [Function.comp_def] using
      (hcoeff.externalRoot h).comp_of_eq
        (f := fun qaw : RestartFourParameterDisplacement ↦ qaw.1)
        analyticAt_fst rfl
  have hdapply : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourDApply d qaw.1.1 h
          ![qaw.2.1 1, qaw.2.1 2, qaw.2.1 3]) p := by
    change AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        (-2 / restartFourC) *
          ((restartFourDelta d qaw.1.1).eval
                (restartFourExternalRoot d qaw.1.1 h) *
              (qaw.2.1 3 * restartFourExternalRoot d qaw.1.1 h +
                qaw.2.1 2) +
            2 * qaw.2.1 1)) p
    exact analyticAt_const.mul
      ((hdelta.mul ((hx 3).mul hroot |>.add (hx 2))).add
        (analyticAt_const.mul (hx 1)))
  have hlinear : AnalyticAt ℝ
      (fun qaw : RestartFourParameterDisplacement ↦
        restartFourEll d qaw.1.1 qaw.1.2 h * qaw.2.1 0) p :=
    hell.mul (hx 0)
  exact (hactualLog.sub hlinear).sub hdapply

/-- One common collar supplies analytic zero-based slices of the joint full
logarithmic remainder. -/
theorem restartFourCurrentPhysicalFullLogMultiplierRemainder_eventually_analyticAt_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar), ∀ h : Fin 2,
      AnalyticAt ℝ
          (restartFourCurrentPhysicalFullLogMultiplierRemainder d hd qa h)
          (0 : RestartFourWeightedDisplacement) ∧
        restartFourCurrentPhysicalFullLogMultiplierRemainder d hd qa h 0 = 0 := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let base : (ℝ × ℝ) → RestartFourParameterDisplacement :=
    fun qa ↦ (qa, 0)
  have hbase : Tendsto base (nhds p) (nhds (p, 0)) := by
    change ContinuousAt base p
    dsimp only [base]
    fun_prop
  have hjoint : ∀ᶠ qaw in nhds (p, 0), ∀ h : Fin 2,
      AnalyticAt ℝ
        (fun y : RestartFourParameterDisplacement ↦
          restartFourCurrentPhysicalFullLogMultiplierRemainder
            d hd y.1 h y.2) qaw := by
    rw [Filter.eventually_all]
    intro h
    exact (restartFourCurrentPhysicalFullLogMultiplierRemainder_joint_analyticAt
      hd h).eventually_analyticAt
  have hone :=
    restartFourCurrentPhysicalExternalMultiplier_fixedSheet_eventually_one hd
  filter_upwards [hbase.eventually hjoint, hone] with qa hqa honeqa
  intro h
  constructor
  · let insert : RestartFourWeightedDisplacement →
        RestartFourParameterDisplacement := fun w ↦ (qa, w)
    have hi : AnalyticAt ℝ insert 0 := analyticAt_const.prod analyticAt_id
    change AnalyticAt ℝ
      ((fun y : RestartFourParameterDisplacement ↦
        restartFourCurrentPhysicalFullLogMultiplierRemainder
          d hd y.1 h y.2) ∘ insert) 0
    exact (hqa h).comp_of_eq hi rfl
  · simp [restartFourCurrentPhysicalFullLogMultiplierRemainder,
      restartFourCurrentParametricPhysicalState_zero, honeqa h]
    have hz : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by
      funext i
      fin_cases i <;> rfl
    rw [hz]
    unfold restartFourDApply
    simp

/-- Cancellation of the complete weight-one core differential of the full
physical logarithmic remainder. -/
theorem restartFourCurrentPhysicalFullLogMultiplierRemainder_coreFirstZero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (h : Fin 2)
    (hrem : AnalyticAt ℝ
      (restartFourCurrentPhysicalFullLogMultiplierRemainder d hd qa h)
      (0 : RestartFourWeightedDisplacement))
    (hactual : AnalyticAt ℝ
      (fun z ↦ restartFourCurrentPhysicalExternalMultiplier d hd qa.1 z h)
      (restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2))
    (hactualOne : restartFourCurrentPhysicalExternalMultiplier d hd qa.1
      (restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2) h = 1)
    (hactualJet : ∀ u deltaC deltaH0 deltaH1 : ℝ,
      (fderiv ℝ (fun z ↦
        restartFourCurrentPhysicalExternalMultiplier d hd qa.1 z h)
        (restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2))
          ![0, u, deltaC, deltaH0, deltaH1, 0, 0] =
        restartFourEll d qa.1 qa.2 h * u +
          restartFourDApply d qa.1 h ![deltaC, deltaH0, deltaH1]) :
    ∀ x : RestartFourCoreDisplacement,
      (fderiv ℝ
        (restartFourCurrentPhysicalFullLogMultiplierRemainder d hd qa h) 0)
          (x, 0) = 0 := by
  intro x
  let wline : ℝ → RestartFourWeightedDisplacement :=
    fun s ↦ (s • x, 0)
  let actualState : ℝ → RestartFourState := fun s ↦
    restartFourCurrentParametricPhysicalState d qa (wline s)
  let actualDirection : RestartFourState :=
    ![0, x 0, x 1, x 2, x 3, 0, 0]
  have hwline : HasDerivAt wline (x, 0) 0 := by
    simpa [wline] using
      (((hasDerivAt_id (x := (0 : ℝ))).smul_const x).prodMk
        (hasDerivAt_const (x := (0 : ℝ))
          (0 : RestartFourExternalDisplacement)))
  have hwlineZero : wline 0 = 0 := by simp [wline]
  have hactualState : HasDerivAt actualState actualDirection 0 := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState] using
        (hasDerivAt_const (x := (0 : ℝ)) qa.2)
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState, smul_eq_mul] using
        (hasDerivAt_id (x := (0 : ℝ))).mul_const (x 0)
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState, smul_eq_mul] using
        ((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 1)).const_add
          (restartFourCriticalB d qa.1 0)
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState, smul_eq_mul] using
        ((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 2)).const_add
          (restartFourCriticalB d qa.1 1)
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState, smul_eq_mul] using
        ((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 3)).const_add
          (restartFourCriticalB d qa.1 2)
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState] using
        (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
    · simpa [actualState, wline, actualDirection,
        restartFourCurrentParametricPhysicalState] using
        (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
  have hactualStateZero : actualState 0 =
      restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2 := by
    funext i
    fin_cases i <;>
      simp [actualState, wline, restartFourCurrentParametricPhysicalState,
        restartFourAffineFixedSheetState]
  have hactualMul : HasDerivAt
      (fun s ↦ restartFourCurrentPhysicalExternalMultiplier d hd qa.1
        (actualState s) h)
      (restartFourEll d qa.1 qa.2 h * x 0 +
        restartFourDApply d qa.1 h ![x 1, x 2, x 3]) 0 := by
    have ht := hactual.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hactualState hactualStateZero.symm
    rw [hactualJet (x 0) (x 1) (x 2) (x 3)] at ht
    change HasDerivAt
      ((fun z ↦ restartFourCurrentPhysicalExternalMultiplier
        d hd qa.1 z h) ∘ actualState) _ 0
    simpa only [actualDirection] using ht
  have hactualLog : HasDerivAt
      (fun s ↦ Real.log
        (restartFourCurrentPhysicalExternalMultiplier d hd qa.1
          (actualState s) h))
      (restartFourEll d qa.1 qa.2 h * x 0 +
        restartFourDApply d qa.1 h ![x 1, x 2, x 3]) 0 := by
    have ht := hactualMul.log (by
      rw [hactualStateZero, hactualOne]
      norm_num)
    simpa [hactualStateZero, hactualOne] using ht
  have hellLinear : HasDerivAt
      (fun s : ℝ ↦ restartFourEll d qa.1 qa.2 h * (s * x 0))
      (restartFourEll d qa.1 qa.2 h * x 0) 0 := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id (x := (0 : ℝ))).mul_const (x 0)).const_mul
        (restartFourEll d qa.1 qa.2 h))
  have hdapplyScale (s : ℝ) :
      restartFourDApply d qa.1 h ![s * x 1, s * x 2, s * x 3] =
        s * restartFourDApply d qa.1 h ![x 1, x 2, x 3] := by
    have hvec : (![s * x 1, s * x 2, s * x 3] : Fin 3 → ℝ) =
        s • ![x 1, x 2, x 3] := by
      funext i
      fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]
    rw [hvec]
    unfold restartFourDApply
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hdapplyLinear : HasDerivAt
      (fun s : ℝ ↦
        restartFourDApply d qa.1 h ![s * x 1, s * x 2, s * x 3])
      (restartFourDApply d qa.1 h ![x 1, x 2, x 3]) 0 := by
    rw [show (fun s : ℝ ↦
        restartFourDApply d qa.1 h ![s * x 1, s * x 2, s * x 3]) =
          fun s : ℝ ↦
            s * restartFourDApply d qa.1 h ![x 1, x 2, x 3] by
      funext s
      exact hdapplyScale s]
    simpa only [id_eq, one_mul] using
      (hasDerivAt_id (x := (0 : ℝ))).mul_const
        (restartFourDApply d qa.1 h ![x 1, x 2, x 3])
  have hexplicit : HasDerivAt
      (fun s ↦ restartFourCurrentPhysicalFullLogMultiplierRemainder
        d hd qa h (wline s)) 0 0 := by
    have ht := (hactualLog.sub hellLinear).sub hdapplyLinear
    have hzeroDeriv :
        restartFourEll d qa.1 qa.2 h * x 0 +
              restartFourDApply d qa.1 h ![x 1, x 2, x 3] -
            restartFourEll d qa.1 qa.2 h * x 0 -
            restartFourDApply d qa.1 h ![x 1, x 2, x 3] = 0 := by ring
    have ht' := ht.congr_deriv hzeroDeriv
    change HasDerivAt
      (((fun s : ℝ ↦ Real.log
          (restartFourCurrentPhysicalExternalMultiplier d hd qa.1
            (restartFourCurrentParametricPhysicalState d qa (s • x, 0)) h)) -
        (fun s : ℝ ↦ restartFourEll d qa.1 qa.2 h * (s * x 0))) -
        (fun s : ℝ ↦
          restartFourDApply d qa.1 h ![s * x 1, s * x 2, s * x 3])) 0 0
    simpa only [actualState, wline] using ht'
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentPhysicalFullLogMultiplierRemainder
        d hd qa h (wline s))
      ((fderiv ℝ
        (restartFourCurrentPhysicalFullLogMultiplierRemainder d hd qa h) 0)
          (x, 0)) 0 :=
    hrem.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hwline hwlineZero.symm
  exact hchain.unique hexplicit

/-- The complete multiplier jet is available at every point of one common
nearby moving fixed-sheet collar. -/
theorem restartFourCurrentPhysicalExternalMultiplier_fixedSheet_eventually_jet
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar), ∀ h : Fin 2,
      ∀ u deltaC deltaH0 deltaH1 : ℝ,
        (fderiv ℝ (fun z ↦
          restartFourCurrentPhysicalExternalMultiplier d hd qa.1 z h)
          (restartFourAffineFixedSheetState
            (restartFourCriticalB d qa.1) qa.2))
            ![0, u, deltaC, deltaH0, deltaH1, 0, 0] =
          restartFourEll d qa.1 qa.2 h * u +
            restartFourDApply d qa.1 h ![deltaC, deltaH0, deltaH1] := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  have eActualAnalytic : ∀ᶠ qa in nhds p, ∀ h : Fin 2,
      AnalyticAt ℝ
        (fun z ↦ restartFourCurrentPhysicalExternalMultiplier d hd qa.1 z h)
        (restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2) := by
    rw [Filter.eventually_all]
    intro h
    exact restartFourCurrentPhysicalExternalMultiplier_fixedSheet_eventually_analyticAt
      hd h
  have eOpen := restartFourPhaseOpenTripleData_eventually_fixedSheetGerm hd
  have eSource :=
    restartFourCurrentFixedSheetCoefficientPoint_eventually_mem_source hd
  have eqmem : ∀ᶠ qa in nhds p, qa.1 ∈ restartFourQInterval :=
    continuousAt_fst.tendsto.eventually (by
      simpa only [p] using restartFour_eventually_parameter_mem hd)
  have eamem : ∀ᶠ qa in nhds p, qa.2 ∈ restartFourAlphaInterval := by
    have ht : Tendsto (fun qa : ℝ × ℝ ↦ qa.2) (nhds p)
        (nhds (d.alpha d.qStar)) := continuousAt_snd
    apply Filter.mem_of_superset
      (ht.eventually (isOpen_Ioo.mem_nhds halphaInterior))
    intro qa hqa
    simpa [restartFourAlphaInterval, restartFourAlphaLowerEndpoint,
      restartFourAlphaUpperEndpoint] using ⟨hqa.1.le, hqa.2.le⟩
  have erootNe := restartFourCoreRoot_ne_fixedSheet_eventually hd
  filter_upwards [eActualAnalytic, eOpen, eSource, eqmem, eamem, erootNe] with
      qa hactual hopen hsource hq ha hrootNe
  intro h u deltaC deltaH0 deltaH1
  have hopenAt : RestartFourPhaseOpenTripleData d
      (restartFourCurrentFixedSheetCoefficientPoint qa) := hopen.self_of_nhds
  have hregular : RestartFourPhaseTwoStepRegularData d
      (restartFourCurrentFixedSheetCoefficientPoint qa) :=
    hopenAt.twoStepRegular hd
  obtain ⟨hminus, hplus, hfactor, _halphaMem, _hcriticalEqns,
      _hcriticalUnique, hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩ := hd.2.2.2.2.2.1 qa.1 hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d qa.1) :=
    (hminus.1.comp hcoreIndex).injective
  have hweightP : restartFourPhaseCoefficientChartToWeight d qa.1
      (restartFourPhaseCoefficientBase qa.2) =
        restartFourWeightP d qa.1 qa.2 := by
    unfold restartFourPhaseCoefficientChartToWeight
    rw [show (restartFourPhaseCoefficientBase qa.2).1 = qa.2 by rfl,
      show generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase qa.2).2 = restartFourP by
        exact restartFourPhaseCoefficientBase_polynomial qa.2]
    exact (restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := qa.1) (a := qa.2) hfactor hcore).2
  have hdetP : (finiteMomentGram 4 (restartFourCoreRoot d qa.1)
      (restartFourWeightP d qa.1 qa.2)).det ≠ 0 := by
    simpa only [restartFourCurrentFixedSheetCoefficientPoint, hweightP] using
      hregular.first.incoming_weight_det_ne
  have hdetQ : (finiteMomentGram 4 (restartFourCoreRoot d qa.1)
      (restartFourWeightQ d qa.1 qa.2)).det ≠ 0 := by
    have ht := hregular.first.partner_raw_det_ne
    change (finiteMomentGram 4 (restartFourCoreRoot d qa.1)
      (restartFourPhasePartnerRawWeight d qa.1 qa.2
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase qa.2).2))).det ≠ 0 at ht
    rw [restartFourPhaseCoefficientBase_polynomial,
      restartFourPhasePartnerRawWeight_P_eq_weightQ hfactor hcore] at ht
    exact ht
  have hroot (i : Fin 6) : AnalyticAt ℝ
      (fun q' ↦ restartFourCoreRoot d q' i) qa.1 := by
    let proj : (Fin 8 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (restartFourCoreIndex i)
    change AnalyticAt ℝ (proj ∘ d.minusRoots) qa.1
    exact (proj.analyticAt _).comp (hd.1 qa.1 hq)
  have hxa : restartFourExternalRoot d qa.1 h ≠ qa.2 :=
    (hdenom qa.2 ha h).1
  exact fderiv_restartFourCurrentPhysicalExternalMultiplier_fixedSheet_apply
    hd h hq hplus hfactor hcore hdetP hdetQ hroot hrootNe hxa
    hsource hopen (hactual h) u deltaC deltaH0 deltaH1

/-- Weighted order two follows from analyticity, the zero face, and the
cancelled weight-one core derivative. -/
theorem restartFourCurrentPhysicalFullLogMultiplierRemainder_weightedOrder
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (h : Fin 2)
    (hrem : AnalyticAt ℝ
      (restartFourCurrentPhysicalFullLogMultiplierRemainder d hd qa h)
      (0 : RestartFourWeightedDisplacement))
    (hzero : restartFourCurrentPhysicalFullLogMultiplierRemainder
      d hd qa h 0 = 0)
    (hcore : ∀ x : RestartFourCoreDisplacement,
      (fderiv ℝ
        (restartFourCurrentPhysicalFullLogMultiplierRemainder d hd qa h) 0)
          (x, 0) = 0)
    (x : RestartFourCoreDisplacement)
    (e : RestartFourExternalDisplacement) :
    (fun t : ℝ ↦ restartFourCurrentPhysicalFullLogMultiplierRemainder
      d hd qa h (t • x, t ^ 2 • e)) =O[nhds 0]
        (fun t : ℝ ↦ t ^ 2) := by
  exact weightedQuadraticAlongScaling_of_coreFirstZero
    (restartFourCurrentPhysicalFullLogMultiplierRemainder d hd qa h)
    hrem.contDiffAt hzero hcore x e

/-- The full logarithmic remainder has weighted order two uniformly over a
single nearby moving `(q,a)` collar. -/
theorem restartFourCurrentPhysicalFullLogMultiplierRemainder_weightedOrder_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∀ h : Fin 2, ∀ x : RestartFourCoreDisplacement,
        ∀ e : RestartFourExternalDisplacement,
          (fun t : ℝ ↦
            restartFourCurrentPhysicalFullLogMultiplierRemainder
              d hd qa h (t • x, t ^ 2 • e)) =O[nhds 0]
            (fun t : ℝ ↦ t ^ 2) := by
  have hrem :=
    restartFourCurrentPhysicalFullLogMultiplierRemainder_eventually_analyticAt_zero
      hd
  have hactual : ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∀ h : Fin 2,
        AnalyticAt ℝ
          (fun z ↦ restartFourCurrentPhysicalExternalMultiplier d hd qa.1 z h)
          (restartFourAffineFixedSheetState
            (restartFourCriticalB d qa.1) qa.2) := by
    rw [Filter.eventually_all]
    intro h
    exact restartFourCurrentPhysicalExternalMultiplier_fixedSheet_eventually_analyticAt
      hd h
  have hone :=
    restartFourCurrentPhysicalExternalMultiplier_fixedSheet_eventually_one hd
  have hjet :=
    restartFourCurrentPhysicalExternalMultiplier_fixedSheet_eventually_jet
      hd halphaInterior
  filter_upwards [hrem, hactual, hone, hjet] with qa hremqa hactualqa honeqa hjetqa
  intro h x e
  have hcore :=
    restartFourCurrentPhysicalFullLogMultiplierRemainder_coreFirstZero
      hd qa h (hremqa h).1 (hactualqa h) (honeqa h) (hjetqa h)
  exact restartFourCurrentPhysicalFullLogMultiplierRemainder_weightedOrder
    hd qa h (hremqa h).1 (hremqa h).2 hcore x e

/-- Joint moving-parameter weighted scaling of the full logarithmic
remainder. -/
def restartFourCurrentPhysicalScaledFullLogMultiplierRemainder
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (h : Fin 2) (pt : RestartFourScaleParameter × ℝ) : ℝ :=
  restartFourCurrentPhysicalFullLogMultiplierRemainder d hd
    (restartFourCurrentQAFromOffset d pt.1) h
    (pt.2 • pt.1.2.1, pt.2 ^ 2 • pt.1.2.2)

private theorem restartFourCurrentPhysicalWeightedScaleInput_analyticAt_full
    (d : RestartFourAlgebraicData)
    (pt₀ : RestartFourScaleParameter × ℝ) :
    AnalyticAt ℝ (restartFourCurrentPhysicalWeightedScaleInput d) pt₀ := by
  have hqa : AnalyticAt ℝ
      (fun pt : RestartFourScaleParameter × ℝ ↦
        (d.qStar, d.alpha d.qStar) + pt.1.1) pt₀ :=
    analyticAt_const.add (analyticAt_fst.comp analyticAt_fst)
  have hx (j : Fin 4) : AnalyticAt ℝ
      (fun pt : RestartFourScaleParameter × ℝ ↦
        pt.2 * pt.1.2.1 j) pt₀ := by
    let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    exact analyticAt_snd.mul
      ((proj.analyticAt _).comp (analyticAt_fst.comp
        (analyticAt_snd.comp analyticAt_fst)))
  have he (g : Fin 2) : AnalyticAt ℝ
      (fun pt : RestartFourScaleParameter × ℝ ↦
        pt.2 ^ 2 * pt.1.2.2 g) pt₀ := by
    let proj : RestartFourExternalDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    exact (analyticAt_snd.pow 2).mul
      ((proj.analyticAt _).comp (analyticAt_snd.comp
        (analyticAt_snd.comp analyticAt_fst)))
  have hweighted : AnalyticAt ℝ
      (fun pt : RestartFourScaleParameter × ℝ ↦
        ((pt.2 • pt.1.2.1, pt.2 ^ 2 • pt.1.2.2) :
          RestartFourWeightedDisplacement)) pt₀ := by
    apply AnalyticAt.prod
    · apply AnalyticAt.pi
      intro j
      simpa [Pi.smul_apply, smul_eq_mul] using hx j
    · apply AnalyticAt.pi
      intro g
      simpa [Pi.smul_apply, smul_eq_mul] using he g
  change AnalyticAt ℝ
    (fun pt : RestartFourScaleParameter × ℝ ↦
      ((d.qStar, d.alpha d.qStar) + pt.1.1,
        (pt.2 • pt.1.2.1, pt.2 ^ 2 • pt.1.2.2))) pt₀
  simpa [restartFourCurrentPhysicalWeightedScaleInput,
    restartFourCurrentQAFromOffset] using hqa.prod hweighted

private theorem restartFourCurrentPhysicalWeightedScaleInput_full_zero
    (d : RestartFourAlgebraicData)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    restartFourCurrentPhysicalWeightedScaleInput d
        (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0) =
      ((d.qStar, d.alpha d.qStar), 0) := by
  simp [restartFourCurrentPhysicalWeightedScaleInput,
    restartFourCurrentQAFromOffset,
    restartFourCurrentWeightedDirectionCenter]

/-- The jointly scaled full logarithmic remainder is analytic around every
prescribed unscaled direction over the certified base. -/
theorem restartFourCurrentPhysicalScaledFullLogMultiplierRemainder_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    AnalyticAt ℝ
      (restartFourCurrentPhysicalScaledFullLogMultiplierRemainder d hd h)
      (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0) := by
  change AnalyticAt ℝ
    ((fun qaw : RestartFourParameterDisplacement ↦
      restartFourCurrentPhysicalFullLogMultiplierRemainder
        d hd qaw.1 h qaw.2) ∘
      restartFourCurrentPhysicalWeightedScaleInput d)
      (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0)
  exact (restartFourCurrentPhysicalFullLogMultiplierRemainder_joint_analyticAt
    hd h).comp_of_eq
      (restartFourCurrentPhysicalWeightedScaleInput_analyticAt_full d _)
      (restartFourCurrentPhysicalWeightedScaleInput_full_zero d x₀ e₀)

private theorem restartFourCurrentQAFromOffset_tendsto_full
    (d : RestartFourAlgebraicData)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    Tendsto (restartFourCurrentQAFromOffset d)
      (nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀))
      (nhds (d.qStar, d.alpha d.qStar)) := by
  have h : ContinuousAt (restartFourCurrentQAFromOffset d)
      (restartFourCurrentWeightedDirectionCenter x₀ e₀) := by
    unfold restartFourCurrentQAFromOffset
    fun_prop
  have hvalue : restartFourCurrentQAFromOffset d
      (restartFourCurrentWeightedDirectionCenter x₀ e₀) =
        (d.qStar, d.alpha d.qStar) := by
    simp [restartFourCurrentQAFromOffset,
      restartFourCurrentWeightedDirectionCenter]
  rw [← hvalue]
  exact h.tendsto

private theorem restartFourCurrentPhysicalScaledFullLogMultiplierRemainder_face
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    ∀ᶠ p in nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀),
      restartFourCurrentPhysicalScaledFullLogMultiplierRemainder
        d hd h (p, 0) = 0 := by
  have hqa := restartFourCurrentQAFromOffset_tendsto_full d x₀ e₀
  have hzero :=
    restartFourCurrentPhysicalFullLogMultiplierRemainder_eventually_analyticAt_zero
      hd
  filter_upwards [hqa.eventually hzero] with p hp
  change restartFourCurrentPhysicalFullLogMultiplierRemainder d hd
      (restartFourCurrentQAFromOffset d p) h
      ((0 : ℝ) • p.2.1, (0 : ℝ) ^ 2 • p.2.2) = 0
  have hz : (((0 : RestartFourCoreDisplacement),
      (0 : RestartFourExternalDisplacement)) :
        RestartFourWeightedDisplacement) = 0 := by
    ext <;> simp
  rw [zero_smul, zero_pow (by decide), zero_smul, hz]
  exact (hp h).2

private theorem restartFourCurrentPhysicalScaledFullLogMultiplierRemainder_fderiv
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (h : Fin 2)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    ∀ᶠ p in nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀),
      fderiv ℝ
        (restartFourCurrentPhysicalScaledFullLogMultiplierRemainder d hd h)
        (p, 0) (0, 1) = 0 := by
  have hqa := restartFourCurrentQAFromOffset_tendsto_full d x₀ e₀
  have horder :=
    restartFourCurrentPhysicalFullLogMultiplierRemainder_weightedOrder_eventually
      hd halphaInterior
  have hzero :=
    restartFourCurrentPhysicalFullLogMultiplierRemainder_eventually_analyticAt_zero
      hd
  have hscaled :=
    restartFourCurrentPhysicalScaledFullLogMultiplierRemainder_analyticAt
      hd h x₀ e₀
  let insert : RestartFourScaleParameter → RestartFourScaleParameter × ℝ :=
    fun p ↦ (p, 0)
  have hinsert : Tendsto insert
      (nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀))
      (nhds (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0)) := by
    change ContinuousAt insert (restartFourCurrentWeightedDirectionCenter x₀ e₀)
    dsimp only [insert]
    fun_prop
  filter_upwards [hqa.eventually horder, hqa.eventually hzero,
      hinsert.eventually hscaled.eventually_analyticAt] with p hp hz hs
  let qa := restartFourCurrentQAFromOffset d p
  let curve : ℝ → ℝ := fun t ↦
    restartFourCurrentPhysicalFullLogMultiplierRemainder d hd qa h
      (t • p.2.1, t ^ 2 • p.2.2)
  have hO : curve =O[nhds 0] (fun t : ℝ ↦ t ^ 2) := by
    simpa only [curve, qa] using hp h p.2.1 p.2.2
  have hlo : curve =o[nhds 0] (fun t : ℝ ↦ t) :=
    hO.trans_isLittleO (isLittleO_pow_id (by norm_num : 1 < 2))
  have hcurveZero : curve 0 = 0 := by
    change restartFourCurrentPhysicalFullLogMultiplierRemainder d hd qa h
      ((0 : ℝ) • p.2.1, (0 : ℝ) ^ 2 • p.2.2) = 0
    have hwzero : (((0 : RestartFourCoreDisplacement),
        (0 : RestartFourExternalDisplacement)) :
          RestartFourWeightedDisplacement) = 0 := by
      ext <;> simp
    rw [zero_smul, zero_pow (by decide), zero_smul, hwzero]
    exact (hz h).2
  have hderiv : HasDerivAt curve 0 0 := by
    apply HasDerivAt.of_isLittleO
    simpa only [hcurveZero, sub_zero, smul_zero] using hlo
  calc
    fderiv ℝ
        (restartFourCurrentPhysicalScaledFullLogMultiplierRemainder d hd h)
        (p, 0) (0, 1) =
        deriv (fun t ↦
          restartFourCurrentPhysicalScaledFullLogMultiplierRemainder
            d hd h (p, t)) 0 := by
      simpa [ContinuousLinearMap.comp_apply] using
        AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hs
    _ = 0 := by
      change deriv curve 0 = 0
      exact hderiv.deriv

/-- Both external coordinates admit one jointly analytic quadratic
coefficient near an arbitrary prescribed unscaled direction. -/
theorem exists_restartFourCurrentPhysicalFullLogMultiplierRemainder_weightedCoefficient_at
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (x₀ : RestartFourCoreDisplacement)
    (e₀ : RestartFourExternalDisplacement) :
    ∃ coefficient : RestartFourScaleParameter × ℝ → Fin 2 → ℝ,
      AnalyticAt ℝ coefficient
          (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0) ∧
        ∀ᶠ pt in nhds
            (restartFourCurrentWeightedDirectionCenter x₀ e₀, 0),
          ∀ h : Fin 2,
            restartFourCurrentPhysicalScaledFullLogMultiplierRemainder
                d hd h pt =
              pt.2 ^ 2 * coefficient pt h := by
  let p₀ := restartFourCurrentWeightedDirectionCenter x₀ e₀
  choose coefficient hcoefficientAnalytic hcoefficient using
    fun h : Fin 2 ↦ exists_analyticAt_sq_factor_last_at
      (restartFourCurrentPhysicalScaledFullLogMultiplierRemainder_analyticAt
        hd h x₀ e₀)
      (restartFourCurrentPhysicalScaledFullLogMultiplierRemainder_face
        hd h x₀ e₀)
      (restartFourCurrentPhysicalScaledFullLogMultiplierRemainder_fderiv
        hd halphaInterior h x₀ e₀)
  refine ⟨fun pt h ↦ coefficient h pt, ?_, ?_⟩
  · apply AnalyticAt.pi
    exact hcoefficientAnalytic
  · have hall : ∀ᶠ pt in nhds (p₀, 0), ∀ h : Fin 2,
        restartFourCurrentPhysicalScaledFullLogMultiplierRemainder d hd h pt =
          pt.2 ^ 2 * coefficient h pt := by
      rw [Filter.eventually_all]
      exact hcoefficient
    exact hall

/-- On every positive logarithmic representative, the fixed-sheet defect
plus the named `rL` remainder is exactly the cancelled full physical
remainder (with the retained tangent jet subtracted). -/
theorem restartFourCurrentLogDefect_add_remainderL_eq_fullPhysical
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q : ℝ) (c : RestartFourState) (h : Fin 2)
    (hamp : ∀ g : Fin 2, 0 < d.amplitude q g)
    (hfactor :
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd q
          (restartFourLogExternalToPhysical d q c)
          (restartFourScalarExternalIndex h) =
        (restartFourLogExternalToPhysical d q c)
            (restartFourScalarExternalIndex h) *
          restartFourCurrentPhysicalExternalMultiplier d hd q
            (restartFourLogExternalToPhysical d q c) h)
    (hmul : 0 < restartFourCurrentPhysicalExternalMultiplier d hd q
      (restartFourLogExternalToPhysical d q c) h) :
    restartFourCurrentLogDefectAt d hd q (restartFourStateB c) h -
          restartFourDApply d q h
            ![c 2 - restartFourCriticalB d q 0,
              c 3 - restartFourCriticalB d q 1,
              c 4 - restartFourCriticalB d q 2] +
        restartFourCurrentLogTaylorRemainderLAt d hd q c h =
      restartFourCurrentPhysicalFullLogMultiplierRemainder d hd
        (q, c 0) h (restartFourCurrentLogPhysicalDisplacement d q c) := by
  rw [restartFourCurrentLogTaylorRemainderLAt_eq_physical
    hd q c h hamp hfactor hmul]
  let w := restartFourCurrentLogPhysicalDisplacement d q c
  have hstate : restartFourCurrentParametricPhysicalState d (q, c 0) w =
      restartFourLogExternalToPhysical d q c := by
    simpa only [w] using
      restartFourCurrentParametricPhysicalState_logPhysicalDisplacement d q c
  have hwzero : w.1 0 = c 1 := by
    rfl
  have hwB : ![w.1 1, w.1 2, w.1 3] =
      ![c 2 - restartFourCriticalB d q 0,
        c 3 - restartFourCriticalB d q 1,
        c 4 - restartFourCriticalB d q 2] := by
    funext i
    fin_cases i <;> rfl
  have hfixed : restartFourCurrentParametricFixedDefectState d q w.1 =
      ![d.alpha q, 0,
        (restartFourStateB c) 0,
        (restartFourStateB c) 1,
        (restartFourStateB c) 2, 0, 0] := by
    funext i
    fin_cases i <;>
      simp [w, restartFourCurrentLogPhysicalDisplacement,
        restartFourCurrentParametricFixedDefectState,
        restartFourStateB] <;> ring
  have hdefect : restartFourCurrentLogDefectAt d hd q
      (restartFourStateB c) h =
      Real.log (restartFourCurrentScalarExternalMultiplierAt d hd q h
        (restartFourCurrentParametricFixedDefectState d q w.1)) := by
    unfold restartFourCurrentLogDefectAt
    rw [hfixed]
  unfold restartFourCurrentPhysicalLogMultiplierRemainder
    restartFourCurrentPhysicalFullLogMultiplierRemainder
  rw [hstate, hdefect, hwzero, hwB]
  ring

end

end ProofProject
