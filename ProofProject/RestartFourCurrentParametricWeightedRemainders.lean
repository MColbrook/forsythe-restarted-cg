module

public import ProofProject.RestartFourCurrentParametricCoreCubic
public import ProofProject.RestartFourCurrentDisplacedExternalScalarJet
public import ProofProject.WeightedTaylorToolkit

@[expose] public section


/-!
# Physical weighted remainders on the moving restart-four chart

The logarithmic chart is analytic at positive external mass, while its
weighted limit has external mass zero. The correct Taylor calculation is
therefore performed first in the physical external variables. This file
builds the complete first jet at every nearby `(q,a)` fixed-sheet point and
defines the physical extensions of the four named remainders.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter Set
open scoped BigOperators

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)
local notation "RestartFourExternalDisplacement" => (Fin 2 → ℝ)
local notation "RestartFourWeightedDisplacement" =>
  (RestartFourCoreDisplacement × RestartFourExternalDisplacement)

set_option maxHeartbeats 8000000

/-- The physical scalar-chart input based at the moving fixed sheet. -/
def restartFourCurrentParametricPhysicalState
    (d : RestartFourAlgebraicData) (qa : ℝ × ℝ)
    (w : RestartFourWeightedDisplacement) : RestartFourState :=
  ![qa.2, w.1 0,
    restartFourCriticalB d qa.1 0 + w.1 1,
    restartFourCriticalB d qa.1 1 + w.1 2,
    restartFourCriticalB d qa.1 2 + w.1 3,
    w.2 0, w.2 1]

@[simp]
theorem restartFourCurrentParametricPhysicalState_zero
    (d : RestartFourAlgebraicData) (qa : ℝ × ℝ) :
    restartFourCurrentParametricPhysicalState d qa 0 =
      restartFourAffineFixedSheetState (restartFourCriticalB d qa.1) qa.2 := by
  funext i
  fin_cases i <;>
    simp [restartFourCurrentParametricPhysicalState,
      restartFourAffineFixedSheetState]

/-- The current return in physical scalar coordinates. -/
def restartFourCurrentParametricPhysicalReturn
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (w : RestartFourWeightedDisplacement) :
    RestartFourState :=
  restartFourCurrentCertifiedIntrinsicScalarReturn d hd qa.1
    (restartFourCurrentParametricPhysicalState d qa w)

/-- Both physical external columns and all four core columns assembled into
one exact first derivative at a moving fixed-sheet point. -/
theorem restartFourCurrentCertifiedIntrinsicScalarReturn_fullWeightedFirstJet_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∃ rho : Fin 2 → ℝ, ∀ u db₀ db₁ db₂ e₀ e₁ : ℝ,
        (fderiv ℝ
          (restartFourCurrentCertifiedIntrinsicScalarReturn d hd qa.1)
          (restartFourAffineFixedSheetState
            (restartFourCriticalB d qa.1) qa.2))
            ![0, u, db₀, db₁, db₂, e₀, e₁] =
          ![restartFourKappa d qa.1 qa.2 * u + rho 0 * e₀ + rho 1 * e₁,
            u + restartFourNormalCoeff d qa.1 qa.2 0 * e₀ +
                restartFourNormalCoeff d qa.1 qa.2 1 * e₁,
            db₀ + d.tangent qa.1 qa.2 0 0 * e₀ +
                d.tangent qa.1 qa.2 1 0 * e₁,
            db₁ + d.tangent qa.1 qa.2 0 1 * e₀ +
                d.tangent qa.1 qa.2 1 1 * e₁,
            db₂ + d.tangent qa.1 qa.2 0 2 * e₀ +
                d.tangent qa.1 qa.2 1 2 * e₁,
            e₀, e₁] := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let base : (ℝ × ℝ) → ℝ × RestartFourState :=
    restartFourCurrentQuadraticCoefficientBase d
  have hbase : Tendsto base (nhds p)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    change ContinuousAt (restartFourCurrentQuadraticCoefficientBase d) p
    exact (restartFourCurrentQuadraticCoefficientBase_analyticAt hd).continuousAt
  have ejoint : ∀ᶠ qa in nhds p,
      AnalyticAt ℝ
        (fun qz : ℝ × RestartFourState ↦
          restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2)
        (base qa) :=
    hbase.eventually
      (restartFourCurrentCertifiedIntrinsicScalarReturn_joint_analyticAt hd
        ).eventually_analyticAt
  have ezeroJoint : ∀ᶠ qa in nhds p,
      AnalyticAt ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
        (base qa) :=
    hbase.eventually
      (restartFourCurrentZeroExternalReturnRestriction_analyticAt hd
        ).eventually_analyticAt
  have ecore := restartFourCurrentFixedSheet_fullCore_fderiv_eventually hd
  have eexternal :=
    restartFourCurrentCertifiedIntrinsicScalarReturn_external_fixedSheet_eventually
      hd halphaInterior
  filter_upwards [ejoint, ezeroJoint, ecore, eexternal] with
      qa hjoint hzeroJoint hcore hext
  let z₀ := restartFourAffineFixedSheetState
    (restartFourCriticalB d qa.1) qa.2
  let F := restartFourCurrentCertifiedIntrinsicScalarReturn d hd qa.1
  let joint := fun qz : ℝ × RestartFourState ↦
    restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2
  have hF : AnalyticAt ℝ F z₀ := by
    let insert : RestartFourState → ℝ × RestartFourState :=
      fun z ↦ (qa.1, z)
    have hi : AnalyticAt ℝ insert z₀ :=
      analyticAt_const.prod analyticAt_id
    change AnalyticAt ℝ (joint ∘ insert) z₀
    exact hjoint.comp_of_eq hi (by
      simp [insert, base, z₀,
        restartFourCurrentQuadraticCoefficientBase])
  have hcoreFixed (u db₀ db₁ db₂ : ℝ) :
      (fderiv ℝ F z₀) ![0, u, db₀, db₁, db₂, 0, 0] =
        ![restartFourKappa d qa.1 qa.2 * u,
          u, db₀, db₁, db₂, 0, 0] := by
    let direction : RestartFourState := ![0, u, db₀, db₁, db₂, 0, 0]
    let returned : RestartFourState :=
      ![restartFourKappa d qa.1 qa.2 * u,
        u, db₀, db₁, db₂, 0, 0]
    let line : ℝ → RestartFourState := fun s ↦ z₀ + s • direction
    let parameterLine : ℝ → ℝ × RestartFourState :=
      fun s ↦ (qa.1, line s)
    have hline : HasDerivAt line direction 0 := by
      simpa [line] using
        ((hasDerivAt_id (x := (0 : ℝ))).smul_const direction).const_add z₀
    have hlineZero : line 0 = z₀ := by simp [line]
    have hparameter : HasDerivAt parameterLine (0, direction) 0 :=
      (hasDerivAt_const (x := (0 : ℝ)) qa.1).prodMk hline
    have hparameterZero : parameterLine 0 = (qa.1, z₀) := by
      simp [parameterLine, hlineZero]
    have hrestricted : HasDerivAt
        (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
          (parameterLine s)) returned 0 := by
      change HasDerivAt
        (restartFourCurrentZeroExternalReturnRestriction hd ∘ parameterLine)
        returned 0
      have ht := hzeroJoint.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hparameter (by
          simpa only [base, z₀,
            restartFourCurrentQuadraticCoefficientBase] using
              hparameterZero.symm)
      rw [hcore u db₀ db₁ db₂] at ht
      simpa only [direction, returned] using ht
    have heq :
        (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
          (parameterLine s)) = fun s ↦ F (line s) := by
      funext s
      unfold restartFourCurrentZeroExternalReturnRestriction
      have hp : restartFourCurrentZeroExternalProjection (parameterLine s) =
          (qa.1, line s) := by
        apply Prod.ext
        · rfl
        · funext i
          fin_cases i <;>
            simp [restartFourCurrentZeroExternalProjection, parameterLine,
              line, z₀, direction, restartFourAffineFixedSheetState]
      rw [hp]
    have hreturned : HasDerivAt (fun s ↦ F (line s)) returned 0 := by
      rw [← heq]
      exact hrestricted
    have hfull : HasDerivAt (fun s ↦ F (line s))
        ((fderiv ℝ F z₀) direction) 0 :=
      hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hlineZero.symm
    simpa only [F, z₀, direction, returned] using hfull.unique hreturned
  have hextFixed (g : Fin 2) : ∃ rho : ℝ,
      (fderiv ℝ F z₀)
          ![0, 0, 0, 0, 0,
            if (0 : Fin 2) = g then 1 else 0,
            if (1 : Fin 2) = g then 1 else 0] =
        ![rho,
          restartFourNormalCoeff d qa.1 qa.2 g,
          d.tangent qa.1 qa.2 g 0,
          d.tangent qa.1 qa.2 g 1,
          d.tangent qa.1 qa.2 g 2,
          if (0 : Fin 2) = g then 1 else 0,
          if (1 : Fin 2) = g then 1 else 0] := by
    obtain ⟨rho, hreturned⟩ := hext g
    let direction : RestartFourState :=
      ![0, 0, 0, 0, 0,
        if (0 : Fin 2) = g then 1 else 0,
        if (1 : Fin 2) = g then 1 else 0]
    let curve : ℝ → RestartFourState :=
      restartFourCurrentExternalScalarStateCurve d qa.1 qa.2 g
    have hcurveEq : curve = fun t ↦ z₀ + t • direction := by
      funext t i
      fin_cases g <;> fin_cases i <;>
        simp [curve, z₀, direction,
          restartFourCurrentExternalScalarStateCurve,
          restartFourScaledCoreExternalStateCurve,
          restartFourAffineFixedSheetState]
    have hcurve : HasDerivAt curve direction 0 := by
      rw [hcurveEq]
      simpa using
        ((hasDerivAt_id (x := (0 : ℝ))).smul_const direction).const_add z₀
    have hcurveZero : curve 0 = z₀ := by rw [hcurveEq]; simp
    have hfull : HasDerivAt (fun t ↦ F (curve t))
        ((fderiv ℝ F z₀) direction) 0 :=
      hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hcurve hcurveZero.symm
    refine ⟨rho, ?_⟩
    have hu := hfull.unique (by simpa only [F, curve] using hreturned)
    simpa only [F, z₀, direction] using hu
  obtain ⟨rho₀, hzero⟩ := hextFixed 0
  obtain ⟨rho₁, hone⟩ := hextFixed 1
  let rho : Fin 2 → ℝ := ![rho₀, rho₁]
  let L := fderiv ℝ F z₀
  let core (u db₀ db₁ db₂ : ℝ) : RestartFourState :=
    ![0, u, db₀, db₁, db₂, 0, 0]
  let ext₀ : RestartFourState := ![0, 0, 0, 0, 0, 1, 0]
  let ext₁ : RestartFourState := ![0, 0, 0, 0, 0, 0, 1]
  have hExt₀ : L ext₀ =
      ![rho₀, restartFourNormalCoeff d qa.1 qa.2 0,
        d.tangent qa.1 qa.2 0 0, d.tangent qa.1 qa.2 0 1,
        d.tangent qa.1 qa.2 0 2, 1, 0] := by
    simpa [L, ext₀] using hzero
  have hExt₁ : L ext₁ =
      ![rho₁, restartFourNormalCoeff d qa.1 qa.2 1,
        d.tangent qa.1 qa.2 1 0, d.tangent qa.1 qa.2 1 1,
        d.tangent qa.1 qa.2 1 2, 0, 1] := by
    simpa [L, ext₁] using hone
  refine ⟨rho, ?_⟩
  intro u db₀ db₁ db₂ e₀ e₁
  have hCore : L (core u db₀ db₁ db₂) =
      ![restartFourKappa d qa.1 qa.2 * u,
        u, db₀, db₁, db₂, 0, 0] := by
    simpa only [L, F, z₀, core] using hcoreFixed u db₀ db₁ db₂
  have hdecomp : ![0, u, db₀, db₁, db₂, e₀, e₁] =
      core u db₀ db₁ db₂ + e₀ • ext₀ + e₁ • ext₁ := by
    funext i
    fin_cases i <;> simp [core, ext₀, ext₁]
  rw [hdecomp, map_add, map_add, map_smul, map_smul,
    hCore, hExt₀, hExt₁]
  funext i
  fin_cases i <;> simp [rho] <;> ring

/-- Fixed-parameter analyticity at every point of the same nearby moving
fixed sheet. -/
theorem restartFourCurrentCertifiedIntrinsicScalarReturn_fixedSheet_eventually_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      AnalyticAt ℝ
        (restartFourCurrentCertifiedIntrinsicScalarReturn d hd qa.1)
        (restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2) := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let base : (ℝ × ℝ) → ℝ × RestartFourState :=
    restartFourCurrentQuadraticCoefficientBase d
  have hbase : Tendsto base (nhds p)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    change ContinuousAt (restartFourCurrentQuadraticCoefficientBase d) p
    exact (restartFourCurrentQuadraticCoefficientBase_analyticAt hd).continuousAt
  have ejoint : ∀ᶠ qa in nhds p,
      AnalyticAt ℝ
        (fun qz : ℝ × RestartFourState ↦
          restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2)
        (base qa) :=
    hbase.eventually
      (restartFourCurrentCertifiedIntrinsicScalarReturn_joint_analyticAt hd
        ).eventually_analyticAt
  filter_upwards [ejoint] with qa hjoint
  let insert : RestartFourState → ℝ × RestartFourState :=
    fun z ↦ (qa.1, z)
  have hi : AnalyticAt ℝ insert
      (restartFourAffineFixedSheetState
        (restartFourCriticalB d qa.1) qa.2) :=
    analyticAt_const.prod analyticAt_id
  change AnalyticAt ℝ
    ((fun qz : ℝ × RestartFourState ↦
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2) ∘
      insert) _
  exact hjoint.comp_of_eq hi (by
    simp [insert, base, restartFourCurrentQuadraticCoefficientBase])

/-- Physical recovery-coordinate remainder.  Linear external terms are
intentionally retained because external mass has weight two. -/
def restartFourCurrentPhysicalRemainderA
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (w : RestartFourWeightedDisplacement) : ℝ :=
  restartFourCurrentParametricPhysicalReturn d hd qa w 0 - qa.2 -
    restartFourKappa d qa.1 qa.2 * w.1 0

/-- The four physical normal/tangent remainders after removing the actual
pure-normal quadratic term and both exact external columns. -/
def restartFourCurrentPhysicalRemainderCore
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (w : RestartFourWeightedDisplacement) :
    Fin 4 → ℝ :=
  let y := restartFourCurrentParametricPhysicalReturn d hd qa w
  ![y 1 - w.1 0 -
      restartFourCurrentActualBeta d hd qa * w.1 0 ^ 2 -
      (restartFourNormalCoeff d qa.1 qa.2 0 * w.2 0 +
        restartFourNormalCoeff d qa.1 qa.2 1 * w.2 1),
    y 2 - (restartFourCriticalB d qa.1 0 + w.1 1) -
      restartFourCurrentActualQTwo d hd qa 0 * w.1 0 ^ 2 -
      (d.tangent qa.1 qa.2 0 0 * w.2 0 +
        d.tangent qa.1 qa.2 1 0 * w.2 1),
    y 3 - (restartFourCriticalB d qa.1 1 + w.1 2) -
      restartFourCurrentActualQTwo d hd qa 1 * w.1 0 ^ 2 -
      (d.tangent qa.1 qa.2 0 1 * w.2 0 +
        d.tangent qa.1 qa.2 1 1 * w.2 1),
    y 4 - (restartFourCriticalB d qa.1 2 + w.1 3) -
      restartFourCurrentActualQTwo d hd qa 2 * w.1 0 ^ 2 -
      (d.tangent qa.1 qa.2 0 2 * w.2 0 +
        d.tangent qa.1 qa.2 1 2 * w.2 1)]

/-- Setting physical external mass to zero recovers the moving core return. -/
theorem restartFourCurrentParametricPhysicalReturn_zeroExternal
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (x : RestartFourCoreDisplacement) :
    restartFourCurrentParametricPhysicalReturn d hd qa (x, 0) =
      restartFourCurrentParametricCoreReturn d hd qa x := by
  unfold restartFourCurrentParametricPhysicalReturn
    restartFourCurrentParametricCoreReturn
    restartFourCurrentZeroExternalReturnRestriction
  have hstate : restartFourCurrentParametricPhysicalState d qa (x, 0) =
      restartFourCurrentParametricCoreState d qa x := by
    funext i
    fin_cases i <;>
      simp [restartFourCurrentParametricPhysicalState,
        restartFourCurrentParametricCoreState]
  rw [hstate]
  have hproj : restartFourCurrentZeroExternalProjection
      (qa.1, restartFourCurrentParametricCoreState d qa x) =
      (qa.1, restartFourCurrentParametricCoreState d qa x) := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [restartFourCurrentZeroExternalProjection,
          restartFourCurrentParametricCoreState]
  rw [hproj]

/-- On the zero-external face the physical four-vector is exactly the cubic
moving-core remainder above. -/
theorem restartFourCurrentPhysicalRemainderCore_zeroExternal
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (qa : ℝ × ℝ) (x : RestartFourCoreDisplacement) :
    restartFourCurrentPhysicalRemainderCore d hd qa (x, 0) =
      restartFourCurrentParametricCoreIncrement d hd qa x -
        x 0 ^ 2 •
          ![restartFourCurrentActualBeta d hd qa,
            restartFourCurrentActualQTwo d hd qa 0,
            restartFourCurrentActualQTwo d hd qa 1,
            restartFourCurrentActualQTwo d hd qa 2] := by
  rw [restartFourCurrentPhysicalRemainderCore,
    restartFourCurrentParametricPhysicalReturn_zeroExternal hd]
  funext i
  fin_cases i <;>
    simp [restartFourCurrentParametricCoreIncrement] <;> ring

/-- Each nearby physical return is analytic at its zero-external moving
fixed-sheet base. -/
theorem restartFourCurrentParametricPhysicalReturn_eventually_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      AnalyticAt ℝ (restartFourCurrentParametricPhysicalReturn d hd qa)
        (0 : RestartFourWeightedDisplacement) := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let base : (ℝ × ℝ) → ℝ × RestartFourState :=
    restartFourCurrentQuadraticCoefficientBase d
  have hbase : Tendsto base (nhds p)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    change ContinuousAt (restartFourCurrentQuadraticCoefficientBase d) p
    exact (restartFourCurrentQuadraticCoefficientBase_analyticAt hd).continuousAt
  have ejoint : ∀ᶠ qa in nhds p,
      AnalyticAt ℝ
        (fun qz : ℝ × RestartFourState ↦
          restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2)
        (base qa) :=
    hbase.eventually
      (restartFourCurrentCertifiedIntrinsicScalarReturn_joint_analyticAt hd
        ).eventually_analyticAt
  filter_upwards [ejoint] with qa hjoint
  let insert : RestartFourWeightedDisplacement → ℝ × RestartFourState :=
    fun w ↦ (qa.1, restartFourCurrentParametricPhysicalState d qa w)
  have hinsert : AnalyticAt ℝ insert
      (0 : RestartFourWeightedDisplacement) := by
    apply analyticAt_const.prod
    apply AnalyticAt.pi
    intro i
    have hx (j : Fin 4) : AnalyticAt ℝ
        (fun w : RestartFourWeightedDisplacement ↦ w.1 j) 0 := by
      let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) j
      exact (proj.analyticAt _).comp analyticAt_fst
    have he (g : Fin 2) : AnalyticAt ℝ
        (fun w : RestartFourWeightedDisplacement ↦ w.2 g) 0 := by
      let proj : RestartFourExternalDisplacement →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) g
      exact (proj.analyticAt _).comp analyticAt_snd
    fin_cases i
    · exact analyticAt_const
    · simpa [restartFourCurrentParametricPhysicalState] using hx 0
    · exact analyticAt_const.add (hx 1)
    · exact analyticAt_const.add (hx 2)
    · exact analyticAt_const.add (hx 3)
    · simpa [restartFourCurrentParametricPhysicalState] using he 0
    · simpa [restartFourCurrentParametricPhysicalState] using he 1
  have hinsertZero : insert 0 = base qa := by
    apply Prod.ext
    · rfl
    · simpa [insert, base, restartFourCurrentQuadraticCoefficientBase] using
        restartFourCurrentParametricPhysicalState_zero d qa
  change AnalyticAt ℝ
    ((fun qz : ℝ × RestartFourState ↦
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2) ∘
      insert) 0
  exact hjoint.comp_of_eq hinsert hinsertZero

/-- The two physical core-remainder maps are analytic throughout the same
nearby family. -/
theorem restartFourCurrentPhysicalRemainders_eventually_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      AnalyticAt ℝ (restartFourCurrentPhysicalRemainderA d hd qa) 0 ∧
      AnalyticAt ℝ (restartFourCurrentPhysicalRemainderCore d hd qa) 0 := by
  filter_upwards [restartFourCurrentParametricPhysicalReturn_eventually_analyticAt hd]
      with qa hreturn
  have hout (i : Fin 7) : AnalyticAt ℝ
      (fun w ↦ restartFourCurrentParametricPhysicalReturn d hd qa w i) 0 := by
    let proj : RestartFourState →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    exact (proj.analyticAt _).comp hreturn
  have hx (j : Fin 4) : AnalyticAt ℝ
      (fun w : RestartFourWeightedDisplacement ↦ w.1 j) 0 := by
    let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    exact (proj.analyticAt _).comp analyticAt_fst
  have he (g : Fin 2) : AnalyticAt ℝ
      (fun w : RestartFourWeightedDisplacement ↦ w.2 g) 0 := by
    let proj : RestartFourExternalDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) g
    exact (proj.analyticAt _).comp analyticAt_snd
  constructor
  · exact ((hout 0).sub analyticAt_const).sub (analyticAt_const.mul (hx 0))
  · apply AnalyticAt.pi
    intro i
    fin_cases i
    · exact ((((hout 1).sub (hx 0)).sub
          (analyticAt_const.mul ((hx 0).pow 2))).sub
        ((analyticAt_const.mul (he 0)).add
          (analyticAt_const.mul (he 1))))
    · exact ((((hout 2).sub (analyticAt_const.add (hx 1))).sub
          (analyticAt_const.mul ((hx 0).pow 2))).sub
        ((analyticAt_const.mul (he 0)).add
          (analyticAt_const.mul (he 1))))
    · exact ((((hout 3).sub (analyticAt_const.add (hx 2))).sub
          (analyticAt_const.mul ((hx 0).pow 2))).sub
        ((analyticAt_const.mul (he 0)).add
          (analyticAt_const.mul (he 1))))
    · exact ((((hout 4).sub (analyticAt_const.add (hx 3))).sub
          (analyticAt_const.mul ((hx 0).pow 2))).sub
        ((analyticAt_const.mul (he 0)).add
          (analyticAt_const.mul (he 1))))

/-- The physical core remainder has no ordinary first-order term: the two
external columns were subtracted exactly, while `U²` has zero first jet. -/
theorem restartFourCurrentPhysicalRemainderCore_eventually_fderiv_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∀ w : RestartFourWeightedDisplacement,
        (fderiv ℝ (restartFourCurrentPhysicalRemainderCore d hd qa) 0) w =
          0 := by
  filter_upwards [restartFourCurrentPhysicalRemainders_eventually_analyticAt hd,
    restartFourCurrentCertifiedIntrinsicScalarReturn_fullWeightedFirstJet_eventually
      hd halphaInterior,
    restartFourCurrentCertifiedIntrinsicScalarReturn_fixedSheet_eventually_analyticAt
      hd] with qa hsmooth hjet hfixedAnalytic
  obtain ⟨rho, hjet⟩ := hjet
  intro w
  let line : ℝ → RestartFourWeightedDisplacement := fun s ↦ s • w
  let stateDirection : RestartFourState :=
    ![0, w.1 0, w.1 1, w.1 2, w.1 3, w.2 0, w.2 1]
  let returned : RestartFourState :=
    ![restartFourKappa d qa.1 qa.2 * w.1 0 +
          rho 0 * w.2 0 + rho 1 * w.2 1,
      w.1 0 + restartFourNormalCoeff d qa.1 qa.2 0 * w.2 0 +
          restartFourNormalCoeff d qa.1 qa.2 1 * w.2 1,
      w.1 1 + d.tangent qa.1 qa.2 0 0 * w.2 0 +
          d.tangent qa.1 qa.2 1 0 * w.2 1,
      w.1 2 + d.tangent qa.1 qa.2 0 1 * w.2 0 +
          d.tangent qa.1 qa.2 1 1 * w.2 1,
      w.1 3 + d.tangent qa.1 qa.2 0 2 * w.2 0 +
          d.tangent qa.1 qa.2 1 2 * w.2 1,
      w.2 0, w.2 1]
  let z₀ := restartFourAffineFixedSheetState
    (restartFourCriticalB d qa.1) qa.2
  have hline : HasDerivAt line w 0 := by
    simpa [line] using (hasDerivAt_id (x := (0 : ℝ))).smul_const w
  have hlineZero : line 0 = 0 := by simp [line]
  have hstate : HasDerivAt
      (fun s ↦ restartFourCurrentParametricPhysicalState d qa (line s))
      stateDirection 0 := by
    have heq :
        (fun s ↦ restartFourCurrentParametricPhysicalState d qa (line s)) =
          fun s ↦ z₀ + s • stateDirection := by
      funext s i
      fin_cases i <;>
        simp [line, z₀, stateDirection,
          restartFourCurrentParametricPhysicalState,
          restartFourAffineFixedSheetState] <;> ring
    rw [heq]
    simpa using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const stateDirection).const_add z₀
  have hstateZero : restartFourCurrentParametricPhysicalState d qa (line 0) =
      z₀ := by simp [line, z₀]
  have hreturn : HasDerivAt
      (fun s ↦ restartFourCurrentParametricPhysicalReturn d hd qa (line s))
      returned 0 := by
    change HasDerivAt
      (restartFourCurrentCertifiedIntrinsicScalarReturn d hd qa.1 ∘
        fun s ↦ restartFourCurrentParametricPhysicalState d qa (line s))
      returned 0
    have ht := hjet (w.1 0) (w.1 1) (w.1 2) (w.1 3) (w.2 0) (w.2 1)
    have hc := hfixedAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hstate hstateZero.symm
    rw [ht] at hc
    simpa only [stateDirection, returned] using hc
  have hexplicit : HasDerivAt
      (fun s ↦ restartFourCurrentPhysicalRemainderCore d hd qa (line s))
      (0 : Fin 4 → ℝ) 0 := by
    apply hasDerivAt_pi.2
    intro i
    have hret (j : Fin 7) : HasDerivAt
        (fun s ↦ restartFourCurrentParametricPhysicalReturn d hd qa (line s) j)
        (returned j) 0 := hasDerivAt_pi.1 hreturn j
    have hx (j : Fin 4) : HasDerivAt (fun s ↦ (line s).1 j) (w.1 j) 0 := by
      simpa [line] using
        (hasDerivAt_id (x := (0 : ℝ))).mul_const (w.1 j)
    have he (g : Fin 2) : HasDerivAt (fun s ↦ (line s).2 g) (w.2 g) 0 := by
      simpa [line] using
        (hasDerivAt_id (x := (0 : ℝ))).mul_const (w.2 g)
    have huSq : HasDerivAt (fun s ↦ (line s).1 0 ^ 2) 0 0 := by
      simpa [Function.comp_def, line] using
        (hasDerivAt_pow 2 (0 : ℝ)).comp_of_eq 0 (hx 0) (by simp [line])
    fin_cases i
    · convert ((((hret 1).sub (hx 0)).sub
          ((hasDerivAt_const (x := (0 : ℝ))
            (restartFourCurrentActualBeta d hd qa)).mul huSq)).sub
          (((hasDerivAt_const (x := (0 : ℝ))
            (restartFourNormalCoeff d qa.1 qa.2 0)).mul (he 0)).add
           ((hasDerivAt_const (x := (0 : ℝ))
            (restartFourNormalCoeff d qa.1 qa.2 1)).mul (he 1)))) using 1 <;>
        simp [restartFourCurrentPhysicalRemainderCore, returned] <;>
        (try funext s) <;> (try simp) <;> ring
    · convert ((((hret 2).sub ((hasDerivAt_const (x := (0 : ℝ))
          (restartFourCriticalB d qa.1 0)).add (hx 1))).sub
          ((hasDerivAt_const (x := (0 : ℝ))
            (restartFourCurrentActualQTwo d hd qa 0)).mul huSq)).sub
          (((hasDerivAt_const (x := (0 : ℝ))
            (d.tangent qa.1 qa.2 0 0)).mul (he 0)).add
           ((hasDerivAt_const (x := (0 : ℝ))
            (d.tangent qa.1 qa.2 1 0)).mul (he 1)))) using 1 <;>
        simp [restartFourCurrentPhysicalRemainderCore, returned] <;>
        (try funext s) <;> (try simp) <;> ring
    · convert ((((hret 3).sub ((hasDerivAt_const (x := (0 : ℝ))
          (restartFourCriticalB d qa.1 1)).add (hx 2))).sub
          ((hasDerivAt_const (x := (0 : ℝ))
            (restartFourCurrentActualQTwo d hd qa 1)).mul huSq)).sub
          (((hasDerivAt_const (x := (0 : ℝ))
            (d.tangent qa.1 qa.2 0 1)).mul (he 0)).add
           ((hasDerivAt_const (x := (0 : ℝ))
            (d.tangent qa.1 qa.2 1 1)).mul (he 1)))) using 1 <;>
        simp [restartFourCurrentPhysicalRemainderCore, returned] <;>
        (try funext s) <;> (try simp) <;> ring
    · convert ((((hret 4).sub ((hasDerivAt_const (x := (0 : ℝ))
          (restartFourCriticalB d qa.1 2)).add (hx 3))).sub
          ((hasDerivAt_const (x := (0 : ℝ))
            (restartFourCurrentActualQTwo d hd qa 2)).mul huSq)).sub
          (((hasDerivAt_const (x := (0 : ℝ))
            (d.tangent qa.1 qa.2 0 2)).mul (he 0)).add
           ((hasDerivAt_const (x := (0 : ℝ))
            (d.tangent qa.1 qa.2 1 2)).mul (he 1)))) using 1 <;>
        simp [restartFourCurrentPhysicalRemainderCore, returned] <;>
        (try funext s) <;> (try simp) <;> ring
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentPhysicalRemainderCore d hd qa (line s))
      ((fderiv ℝ (restartFourCurrentPhysicalRemainderCore d hd qa) 0) w) 0 :=
    hsmooth.2.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hlineZero.symm
  exact hchain.unique hexplicit

set_option maxHeartbeats 500000 in
/-- The recovery-coordinate remainder vanishes at the moving fixed sheet,
and its derivative vanishes in every weight-one core direction. -/
theorem restartFourCurrentPhysicalRemainderA_eventually_zero_coreFderiv
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      restartFourCurrentPhysicalRemainderA d hd qa 0 = 0 ∧
      ∀ x : RestartFourCoreDisplacement,
        (fderiv ℝ (restartFourCurrentPhysicalRemainderA d hd qa) 0) (x, 0) =
          0 := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let base : (ℝ × ℝ) → ℝ × RestartFourState :=
    restartFourCurrentQuadraticCoefficientBase d
  have hbase : Tendsto base (nhds p)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    change ContinuousAt (restartFourCurrentQuadraticCoefficientBase d) p
    exact (restartFourCurrentQuadraticCoefficientBase_analyticAt hd).continuousAt
  have efixed : ∀ᶠ qa in nhds p,
      restartFourCurrentCertifiedIntrinsicScalarReturn d hd qa.1
          (restartFourAffineFixedSheetState
            (restartFourCriticalB d qa.1) qa.2) =
        restartFourAffineFixedSheetState
          (restartFourCriticalB d qa.1) qa.2 := by
    have h := hbase.eventually
      (restartFourCurrentCertifiedIntrinsicScalarReturn_eventually_fixedSheet hd)
    filter_upwards [h] with qa hqa
    exact hqa
      (by simp [base, restartFourCurrentQuadraticCoefficientBase,
        restartFourAffineFixedSheetState])
      (by simp [base, restartFourCurrentQuadraticCoefficientBase,
        restartFourAffineFixedSheetState])
      (by simp [base, restartFourCurrentQuadraticCoefficientBase,
        restartFourAffineFixedSheetState])
  filter_upwards [restartFourCurrentPhysicalRemainders_eventually_analyticAt hd,
    restartFourCurrentCertifiedIntrinsicScalarReturn_fullWeightedFirstJet_eventually
      hd halphaInterior,
    restartFourCurrentCertifiedIntrinsicScalarReturn_fixedSheet_eventually_analyticAt
      hd,
    efixed] with qa hsmooth hjet hreturnAnalytic hfixed
  obtain ⟨rho, hjet⟩ := hjet
  constructor
  · rw [restartFourCurrentPhysicalRemainderA,
      restartFourCurrentParametricPhysicalReturn,
      restartFourCurrentParametricPhysicalState_zero, hfixed]
    simp [restartFourAffineFixedSheetState]
  · intro x
    let line : ℝ → RestartFourWeightedDisplacement := fun s ↦ (s • x, 0)
    let z₀ := restartFourAffineFixedSheetState
      (restartFourCriticalB d qa.1) qa.2
    let stateDirection : RestartFourState :=
      ![0, x 0, x 1, x 2, x 3, 0, 0]
    have hline : HasDerivAt line (x, 0) 0 := by
      have hx : HasDerivAt (fun s : ℝ ↦ s • x) x 0 := by
        simpa using (hasDerivAt_id (x := (0 : ℝ))).smul_const x
      exact hx.prodMk (hasDerivAt_const 0 0)
    have hlineZero : line 0 = 0 := by simp [line]
    have hstate : HasDerivAt
        (fun s ↦ restartFourCurrentParametricPhysicalState d qa (line s))
        stateDirection 0 := by
      have heq :
          (fun s ↦ restartFourCurrentParametricPhysicalState d qa (line s)) =
            fun s ↦ z₀ + s • stateDirection := by
        funext s i
        fin_cases i <;>
          simp [line, z₀, stateDirection,
            restartFourCurrentParametricPhysicalState,
            restartFourAffineFixedSheetState] <;> ring
      rw [heq]
      simpa using
        ((hasDerivAt_id (x := (0 : ℝ))).smul_const stateDirection).const_add z₀
    have hstateZero :
        restartFourCurrentParametricPhysicalState d qa (line 0) = z₀ := by
      rw [hlineZero, restartFourCurrentParametricPhysicalState_zero]
    have hreturn0 : HasDerivAt
        (fun s ↦ restartFourCurrentParametricPhysicalReturn d hd qa (line s) 0)
        (restartFourKappa d qa.1 qa.2 * x 0) 0 := by
      change HasDerivAt
        (fun s ↦ restartFourCurrentCertifiedIntrinsicScalarReturn d hd qa.1
          (restartFourCurrentParametricPhysicalState d qa (line s)) 0) _ 0
      have hc := hreturnAnalytic.differentiableAt.hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hstate hstateZero.symm
      rw [hjet (x 0) (x 1) (x 2) (x 3) 0 0] at hc
      have hc0 := hasDerivAt_pi.1 hc 0
      simpa [stateDirection] using hc0
    have hx0 : HasDerivAt (fun s ↦ (line s).1 0) (x 0) 0 := by
      simpa [line] using
        (hasDerivAt_id (x := (0 : ℝ))).mul_const (x 0)
    have hexplicit : HasDerivAt
        (fun s ↦ restartFourCurrentPhysicalRemainderA d hd qa (line s))
        0 0 := by
      have ht := (hreturn0.sub_const qa.2).sub
        ((hasDerivAt_const (x := (0 : ℝ))
          (restartFourKappa d qa.1 qa.2)).mul hx0)
      have heq :
          (((fun s ↦
              restartFourCurrentParametricPhysicalReturn d hd qa (line s) 0 -
                qa.2) -
            (fun _ : ℝ ↦ restartFourKappa d qa.1 qa.2) *
              fun s ↦ (line s).1 0)) =ᶠ[nhds 0]
            (fun s ↦ restartFourCurrentPhysicalRemainderA d hd qa (line s)) :=
        Filter.Eventually.of_forall fun s ↦ by rfl
      exact (ht.congr_of_eventuallyEq heq).congr_deriv (by simp [line])
    have hchain : HasDerivAt
        (fun s ↦ restartFourCurrentPhysicalRemainderA d hd qa (line s))
        ((fderiv ℝ (restartFourCurrentPhysicalRemainderA d hd qa) 0)
          (x, 0)) 0 :=
      hsmooth.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hlineZero.symm
    exact hchain.unique hexplicit

set_option maxHeartbeats 50000 in
/-- Pointwise weighted orders for the physical extensions of
the recovery and four normal/tangent remainders, uniformly in the sense that
the statement holds on one common neighbourhood of `(qStar,alpha qStar)`. -/
theorem restartFourCurrentPhysicalRemainders_weightedOrders_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∀ x : RestartFourCoreDisplacement,
      ∀ e : RestartFourExternalDisplacement,
        (fun t : ℝ ↦ restartFourCurrentPhysicalRemainderA d hd qa
          (t • x, t ^ 2 • e)) =O[nhds 0] (fun t : ℝ ↦ t ^ 2) ∧
        (fun t : ℝ ↦ restartFourCurrentPhysicalRemainderCore d hd qa
          (t • x, t ^ 2 • e)) =O[nhds 0] (fun t : ℝ ↦ t ^ 3) := by
  filter_upwards [restartFourCurrentPhysicalRemainders_eventually_analyticAt hd,
    restartFourCurrentPhysicalRemainderA_eventually_zero_coreFderiv
      hd halphaInterior,
    restartFourCurrentPhysicalRemainderCore_eventually_fderiv_zero
      hd halphaInterior,
    restartFourCurrentParametricCoreIncrement_sub_retained_isBigO_cubic_eventually
      hd] with qa hsmooth hA hcoreFirst hcoreCubic
  intro x e
  have hcorePhysical :
      (fun y : RestartFourCoreDisplacement ↦
        restartFourCurrentPhysicalRemainderCore d hd qa (y, 0)) =O[nhds 0]
          (fun y : RestartFourCoreDisplacement ↦ ‖y‖ ^ 3) := by
    exact hcoreCubic.congr (fun y ↦
      (restartFourCurrentPhysicalRemainderCore_zeroExternal hd qa y).symm)
      (fun _ ↦ rfl)
  have hcoreZero : restartFourCurrentPhysicalRemainderCore d hd qa 0 = 0 := by
    have hz := hcorePhysical.eq_zero_imp.self_of_nhds
    change restartFourCurrentPhysicalRemainderCore d hd qa
      ((0 : RestartFourCoreDisplacement),
        (0 : RestartFourExternalDisplacement)) = 0
    exact hz (by simp)
  constructor
  · exact weightedQuadraticAlongScaling_of_coreFirstZero
      (X := RestartFourCoreDisplacement)
      (Y := RestartFourExternalDisplacement) (F := ℝ)
      (restartFourCurrentPhysicalRemainderA d hd qa)
      (hsmooth.1.contDiffAt (n := 2)) hA.1 hA.2 x e
  · exact weightedCubicAlongScaling_of_coreCubic
      (X := RestartFourCoreDisplacement)
      (Y := RestartFourExternalDisplacement)
      (F := Fin 4 → ℝ)
      (restartFourCurrentPhysicalRemainderCore d hd qa)
      (hsmooth.2.contDiffAt (n := 3)) hcoreZero hcoreFirst hcorePhysical x e

end

end ProofProject
