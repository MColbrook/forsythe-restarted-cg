module

public import ProofProject.RestartFourCurrentFullWeightedFirstJet
public import ProofProject.QuadraticRemainder

@[expose] public section


/-!
# The logarithmic multiplier remainder on the zero-external slice

The exact current multiplier is analytic and equals one on the critical
fixed sheet. Restricting to the four weight-one variables `(U,B)` therefore
gives the precise linear form `ell_h U + D_h(B)` plus an ordinary quadratic
remainder. This is the zero-external part of `R_{L,h} = O_w(2)`; dependence
on the weight-two external variables is intentionally left for the joint
weighted Hadamard estimate.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourCoreDisplacement" => (Fin 4 → ℝ)

set_option maxHeartbeats 6000000

/-- The current external multiplier is one at the certified fixed
sheet. -/
@[simp]
theorem restartFourCurrentScalarExternalMultiplier_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2) :
    restartFourCurrentScalarExternalMultiplier d hd h
      (restartFourLeadingEquilibrium d d.qStar) = 1 := by
  let q := d.qStar
  let a := d.alpha q
  let c₀ := restartFourPhaseCoefficientBase a
  let z₀ := restartFourLeadingEquilibrium d q
  have hq : q ∈ restartFourQInterval := by
    simpa only [q] using hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hdetQ := restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hphaseBase : restartFourPhaseCoordinateMap d q c₀ =
      (a, ![0, restartFourC, (restartFourH d q).coeff 0,
        (restartFourH d q).coeff 1]) := by
    simpa only [c₀] using restartFourPhaseCoordinateMap_base
      (d := d) (q := q) (a := a) hdata.2.2.1 hcore hdetQ
  have hstate : restartFourIntrinsicPhaseState
      (restartFourCurrentIntrinsicScalarToRawState d q z₀) =
      restartFourPhaseCoordinateMap d q c₀ := by
    rw [restartFourCurrentIntrinsicScalarToRawState_equilibrium]
    rw [restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicPhaseState_stateOfPhaseExternal]
    simpa [restartFourPhaseIntrinsicBase, a] using hphaseBase.symm
  have hinverse : restartFourCurrentPhaseCoordinateInverse hd q
      (restartFourIntrinsicPhaseState
        (restartFourCurrentIntrinsicScalarToRawState d q z₀)) = c₀ := by
    rw [hstate]
    simpa only [q, a, c₀] using
      restartFourCurrentPhaseCoordinateInverse_apply_map_base hd
  unfold restartFourCurrentScalarExternalMultiplier
  rw [show d.qStar = q by rfl, show restartFourLeadingEquilibrium d q = z₀ by rfl,
    hinverse]
  exact restartFourPhaseExternalMultiplier_base h hdata.2.1 hdata.2.2.1
    hcore hdetQ

/-- Insert the four weight-one displacements `(U,B₀,B₁,B₂)` at the
certified recovery root and with both external masses zero. -/
def restartFourCurrentMultiplierCoreState
    (d : RestartFourAlgebraicData)
    (x : RestartFourCoreDisplacement) : RestartFourState :=
  ![d.alpha d.qStar, x 0,
    restartFourCriticalB d d.qStar 0 + x 1,
    restartFourCriticalB d d.qStar 1 + x 2,
    restartFourCriticalB d d.qStar 2 + x 3,
    0, 0]

@[simp]
theorem restartFourCurrentMultiplierCoreState_zero
    (d : RestartFourAlgebraicData) :
    restartFourCurrentMultiplierCoreState d 0 =
      restartFourLeadingEquilibrium d d.qStar := by
  funext i
  fin_cases i <;>
    simp [restartFourCurrentMultiplierCoreState,
      restartFourLeadingEquilibrium]

theorem restartFourCurrentMultiplierCoreState_analyticAt
    (d : RestartFourAlgebraicData) :
    AnalyticAt ℝ (restartFourCurrentMultiplierCoreState d)
      (0 : RestartFourCoreDisplacement) := by
  apply AnalyticAt.pi
  intro i
  have hcoord (j : Fin 4) : AnalyticAt ℝ
      (fun x : RestartFourCoreDisplacement ↦ x j) 0 := by
    let proj : RestartFourCoreDisplacement →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) j
    exact proj.analyticAt 0
  fin_cases i
  · exact analyticAt_const
  · simpa [restartFourCurrentMultiplierCoreState] using hcoord 0
  · change AnalyticAt ℝ
      ((fun _ : RestartFourCoreDisplacement ↦
          restartFourCriticalB d d.qStar 0) + fun x ↦ x 1) 0
    exact analyticAt_const.add (hcoord 1)
  · change AnalyticAt ℝ
      ((fun _ : RestartFourCoreDisplacement ↦
          restartFourCriticalB d d.qStar 1) + fun x ↦ x 2) 0
    exact analyticAt_const.add (hcoord 2)
  · change AnalyticAt ℝ
      ((fun _ : RestartFourCoreDisplacement ↦
          restartFourCriticalB d d.qStar 2) + fun x ↦ x 3) 0
    exact analyticAt_const.add (hcoord 3)
  · exact analyticAt_const
  · exact analyticAt_const

/-- The exact logarithmic multiplier restricted to the weight-one core
slice. -/
def restartFourCurrentCoreLogMultiplier
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (h : Fin 2) (x : RestartFourCoreDisplacement) : ℝ :=
  Real.log (restartFourCurrentScalarExternalMultiplier d hd h
    (restartFourCurrentMultiplierCoreState d x))

@[simp]
theorem restartFourCurrentCoreLogMultiplier_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2) :
    restartFourCurrentCoreLogMultiplier d hd h 0 = 0 := by
  simp [restartFourCurrentCoreLogMultiplier]

theorem restartFourCurrentCoreLogMultiplier_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2) :
    AnalyticAt ℝ (restartFourCurrentCoreLogMultiplier d hd h)
      (0 : RestartFourCoreDisplacement) := by
  have hm := (restartFourCurrentScalarExternalMultiplier_analyticAt hd h).comp_of_eq
    (restartFourCurrentMultiplierCoreState_analyticAt d)
    (restartFourCurrentMultiplierCoreState_zero d)
  have hbase :
      (restartFourCurrentScalarExternalMultiplier d hd h ∘
        restartFourCurrentMultiplierCoreState d) 0 = 1 := by
    simp
  have hlog := (analyticAt_log (show 0 < (1 : ℝ) by norm_num)).comp_of_eq hm
    hbase
  change AnalyticAt ℝ
    (fun x ↦ Real.log (restartFourCurrentScalarExternalMultiplier d hd h
      (restartFourCurrentMultiplierCoreState d x))) 0
  simpa only [Function.comp_def] using hlog

/-- Exact first derivative of the restricted logarithmic multiplier. -/
theorem fderiv_restartFourCurrentCoreLogMultiplier_apply
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2)
    (x : RestartFourCoreDisplacement) :
    (fderiv ℝ (restartFourCurrentCoreLogMultiplier d hd h) 0) x =
      restartFourEll d d.qStar (d.alpha d.qStar) h * x 0 +
        restartFourDApply d d.qStar h ![x 1, x 2, x 3] := by
  let stateDirection : RestartFourState :=
    ![0, x 0, x 1, x 2, x 3, 0, 0]
  let line : ℝ → RestartFourCoreDisplacement := fun s ↦ s • x
  have hline : HasDerivAt line x 0 := by
    simpa [line] using
      (hasDerivAt_id (x := (0 : ℝ))).smul_const x
  have hlineZero : line 0 = 0 := by simp [line]
  have hstateEq :
      (fun s ↦ restartFourCurrentMultiplierCoreState d (line s)) =
        fun s ↦ restartFourLeadingEquilibrium d d.qStar +
          s • stateDirection := by
    funext s i
    fin_cases i <;>
      simp [line, stateDirection, restartFourCurrentMultiplierCoreState,
        restartFourLeadingEquilibrium]
  have hstate : HasDerivAt
      (fun s ↦ restartFourCurrentMultiplierCoreState d (line s))
      stateDirection 0 := by
    rw [hstateEq]
    simpa using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const stateDirection).const_add
        (restartFourLeadingEquilibrium d d.qStar)
  have hstateZero : restartFourCurrentMultiplierCoreState d (line 0) =
      restartFourLeadingEquilibrium d d.qStar := by
    simp [line]
  have hmult : HasDerivAt
      (fun s ↦ restartFourCurrentScalarExternalMultiplier d hd h
        (restartFourCurrentMultiplierCoreState d (line s)))
      (restartFourEll d d.qStar (d.alpha d.qStar) h * x 0 +
        restartFourDApply d d.qStar h ![x 1, x 2, x 3]) 0 := by
    change HasDerivAt
      (restartFourCurrentScalarExternalMultiplier d hd h ∘
        fun s ↦ restartFourCurrentMultiplierCoreState d (line s))
      (restartFourEll d d.qStar (d.alpha d.qStar) h * x 0 +
        restartFourDApply d d.qStar h ![x 1, x 2, x 3]) 0
    have ht :=
      (restartFourCurrentScalarExternalMultiplier_analyticAt hd h
        ).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
          0 hstate hstateZero.symm
    rw [fderiv_restartFourCurrentScalarExternalMultiplier_apply
      hd h (x 0) (x 1) (x 2) (x 3)] at ht
    simpa only [stateDirection] using ht
  have hlogExplicit : HasDerivAt
      (fun s ↦ restartFourCurrentCoreLogMultiplier d hd h (line s))
      (restartFourEll d d.qStar (d.alpha d.qStar) h * x 0 +
        restartFourDApply d d.qStar h ![x 1, x 2, x 3]) 0 := by
    have ht := hmult.log (by
      rw [hstateZero, restartFourCurrentScalarExternalMultiplier_base hd h]
      norm_num)
    simpa [restartFourCurrentCoreLogMultiplier, hstateZero] using ht
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentCoreLogMultiplier d hd h (line s))
      ((fderiv ℝ (restartFourCurrentCoreLogMultiplier d hd h) 0) x) 0 := by
    exact (restartFourCurrentCoreLogMultiplier_analyticAt hd h).differentiableAt
      |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
  exact hchain.unique hlogExplicit

/-- Two-restart expansion on the zero-external slice: after subtracting the retained
`ell_h U + D_h(B)` first jet, the logarithmic multiplier defect is
quadratic in the four weight-one variables. -/
theorem restartFourCurrentCoreLogMultiplier_remainder_isBigO
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2) :
    (fun x : RestartFourCoreDisplacement ↦
      restartFourCurrentCoreLogMultiplier d hd h x -
        (restartFourEll d d.qStar (d.alpha d.qStar) h * x 0 +
          restartFourDApply d d.qStar h ![x 1, x 2, x 3])) =O[nhds 0]
      (fun x : RestartFourCoreDisplacement ↦ ‖x‖ ^ 2) := by
  have hsmooth : ContDiffAt ℝ 2
      (restartFourCurrentCoreLogMultiplier d hd h) 0 :=
    (restartFourCurrentCoreLogMultiplier_analyticAt hd h).contDiffAt
  have ht := ContDiffAt.quadratic_remainder_isBigO hsmooth
  have heq :
      (fun x : RestartFourCoreDisplacement ↦
        restartFourCurrentCoreLogMultiplier d hd h x -
          restartFourCurrentCoreLogMultiplier d hd h 0 -
          (fderiv ℝ (restartFourCurrentCoreLogMultiplier d hd h) 0)
            (x - 0)) =
      fun x : RestartFourCoreDisplacement ↦
        restartFourCurrentCoreLogMultiplier d hd h x -
          (restartFourEll d d.qStar (d.alpha d.qStar) h * x 0 +
            restartFourDApply d d.qStar h ![x 1, x 2, x 3]) := by
    funext x
    rw [restartFourCurrentCoreLogMultiplier_zero hd h,
      fderiv_restartFourCurrentCoreLogMultiplier_apply hd h]
    simp
  rw [heq] at ht
  simpa only [sub_zero] using ht

end

end ProofProject
