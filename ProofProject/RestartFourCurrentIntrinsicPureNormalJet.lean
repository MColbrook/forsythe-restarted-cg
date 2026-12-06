module

public import ProofProject.RestartFourCurrentIntrinsicTwoStepGerm
public import ProofProject.RestartFourPureNormalPhaseReturnJet

@[expose] public section


/-!
# The pure-normal column in the current intrinsic scalar chart

This file transports the five-coordinate pure-normal phase jet through the
current scalar chart.  The transport is performed along an explicit
coefficient line, so the only inverse-function input is the exact left
inverse property of the already selected joint phase chart.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)

@[simp]
theorem restartFourCurrentIntrinsicScalarToRawState_fixedSheet
    (d : RestartFourAlgebraicData) (q a : ℝ) :
    restartFourCurrentIntrinsicScalarToRawState d q
        (restartFourAffineFixedSheetState (restartFourCriticalB d q) a) =
      restartFourIntrinsicLeadingEquilibrium d q a := by
  funext i
  fin_cases i <;>
    simp [restartFourCurrentIntrinsicScalarToRawState,
      restartFourAffineFixedSheetState,
      restartFourIntrinsicLeadingEquilibrium,
      restartFourIntrinsicStateOfPhaseExternal,
      restartFourPhaseIntrinsicBase]

/-- Packing a phase curve with zero external coordinates just inserts the
five phase derivatives in the first five scalar slots. -/
theorem hasDerivAt_restartFourIntrinsicStateOfPhaseExternal_zero
    {y : ℝ → RestartFourPhaseCoefficientState}
    {y₀ y' : RestartFourPhaseCoefficientState}
    (hy : HasDerivAt y y' 0) (_hy₀ : y 0 = y₀) :
    HasDerivAt
      (fun s ↦ restartFourIntrinsicStateOfPhaseExternal (y s) ![0, 0])
      ![y'.1, y'.2 0, y'.2 1, y'.2 2, y'.2 3, 0, 0] 0 := by
  have hfst : HasDerivAt (fun s ↦ (y s).1) y'.1 0 := by
    exact (hasFDerivAt_fst (p := y 0)).comp_hasDerivAt 0 hy
  have hsnd : HasDerivAt (fun s ↦ (y s).2) y'.2 0 := by
    exact (hasFDerivAt_snd (p := y 0)).comp_hasDerivAt 0 hy
  have hcoord (j : Fin 4) : HasDerivAt (fun s ↦ (y s).2 j) (y'.2 j) 0 := by
    exact ((ContinuousLinearMap.proj (R := ℝ) j :
      (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hsnd)
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · simpa [restartFourIntrinsicStateOfPhaseExternal] using hfst
  · simpa [restartFourIntrinsicStateOfPhaseExternal] using hcoord 0
  · simpa [restartFourIntrinsicStateOfPhaseExternal] using hcoord 1
  · simpa [restartFourIntrinsicStateOfPhaseExternal] using hcoord 2
  · simpa [restartFourIntrinsicStateOfPhaseExternal] using hcoord 3
  · simpa [restartFourIntrinsicStateOfPhaseExternal] using
      (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
  · simpa [restartFourIntrinsicStateOfPhaseExternal] using
      (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))

/-- At fixed `q`, the raw-to-scalar current chart is a translation and hence
preserves every state derivative. -/
theorem hasDerivAt_restartFourCurrentIntrinsicRawToScalarState
    {d : RestartFourAlgebraicData} {q : ℝ}
    {z : ℝ → RestartFourState} {z₀ z' : RestartFourState}
    (hz : HasDerivAt z z' 0) (_hz₀ : z 0 = z₀) :
    HasDerivAt
      (fun s ↦ restartFourCurrentIntrinsicRawToScalarState d q (z s))
      z' 0 := by
  let correction : RestartFourState :=
    ![0, 0,
      restartFourCriticalB d q 0 - restartFourC,
      restartFourCriticalB d q 1 - (restartFourH d q).coeff 0,
      restartFourCriticalB d q 2 - (restartFourH d q).coeff 1,
      0, 0]
  have htranslation :
      (fun s ↦ restartFourCurrentIntrinsicRawToScalarState d q (z s)) =
        fun s ↦ z s + correction := by
    funext s i
    fin_cases i <;>
      simp [restartFourCurrentIntrinsicRawToScalarState, correction] <;> ring
  rw [htranslation]
  exact hz.add_const correction

/-- Along every coefficient line through a point in the selected joint
source, the current phase inverse is eventually the left inverse. -/
theorem restartFourCurrentPhaseCoordinateInverse_eventually_leftInv_line_of_source
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ}
    (hsource : (q, restartFourPhaseCoefficientBase a) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (v : RestartFourPhaseCoefficientState) :
    ∀ᶠ s in nhds (0 : ℝ),
      restartFourCurrentPhaseCoordinateInverse hd q
          (restartFourPhaseCoordinateMap d q
            (restartFourPhaseCoefficientBase a + s • v)) =
        restartFourPhaseCoefficientBase a + s • v := by
  let e := restartFourPhaseCoordinateJointHomeomorph hd
  let c₀ := restartFourPhaseCoefficientBase a
  let jointLine : ℝ → RestartFourParameterCoefficientState := fun s ↦
    (q, c₀ + s • v)
  have hline : Tendsto jointLine (nhds 0) (nhds (q, c₀)) := by
    have hcoeff : HasDerivAt (fun s : ℝ ↦ c₀ + s • v) v 0 := by
      simpa using
        ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
    have hq : ContinuousAt (fun _ : ℝ ↦ q) 0 := continuousAt_const
    have ht := (hq.prodMk hcoeff.continuousAt).tendsto
    simpa [jointLine] using ht
  have hsource : ∀ᶠ s in nhds (0 : ℝ), jointLine s ∈ e.source :=
    hline.eventually (e.open_source.mem_nhds (by
      simpa only [e, c₀] using hsource))
  filter_upwards [hsource] with s hs
  have hleft := e.left_inv hs
  rw [restartFourPhaseCoordinateJointHomeomorph_coe hd] at hleft
  have hsnd := congrArg Prod.snd hleft
  simpa only [e, jointLine, c₀,
    restartFourPhaseCoordinateJointMap,
    restartFourCurrentPhaseCoordinateInverse] using hsnd

/-- Critical-point wrapper for the selected joint phase inverse. -/
theorem restartFourCurrentPhaseCoordinateInverse_eventually_leftInv_line
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (v : RestartFourPhaseCoefficientState) :
    ∀ᶠ s in nhds (0 : ℝ),
      restartFourCurrentPhaseCoordinateInverse hd d.qStar
          (restartFourPhaseCoordinateMap d d.qStar
            (restartFourPhaseCoefficientBase (d.alpha d.qStar) + s • v)) =
        restartFourPhaseCoefficientBase (d.alpha d.qStar) + s • v := by
  exact restartFourCurrentPhaseCoordinateInverse_eventually_leftInv_line_of_source
    hd (restartFourPhaseCoordinateJointBase_mem_source hd) v

/-! ## Explicit current-chart curves -/

/-- The displayed phase curve induced by an affine coefficient line. -/
def restartFourPureNormalCurrentInputPhaseCurve
    (d : RestartFourAlgebraicData)
    (v : RestartFourPhaseCoefficientState) :
    ℝ → RestartFourPhaseCoefficientState := fun s ↦
  restartFourPhaseCoordinateMap d d.qStar
    (restartFourPhaseCoefficientBase (d.alpha d.qStar) + s • v)

/-- The same input curve in the seven current scalar coordinates. -/
def restartFourPureNormalCurrentInputScalarCurve
    (d : RestartFourAlgebraicData)
    (v : RestartFourPhaseCoefficientState) : ℝ → RestartFourState := fun s ↦
  restartFourCurrentIntrinsicRawToScalarState d d.qStar
    (restartFourIntrinsicStateOfPhaseExternal
      (restartFourPureNormalCurrentInputPhaseCurve d v s) ![0, 0])

/-- The parameter-state input curve used to probe the pure-normal column. -/
def restartFourPureNormalCurrentInputParameterCurve
    (d : RestartFourAlgebraicData)
    (v : RestartFourPhaseCoefficientState) :
    ℝ → RestartFourParameterState := fun s ↦
  (d.qStar, restartFourPureNormalCurrentInputScalarCurve d v s)

/-- The returned two-successor phase curve, packed into the current scalar
chart with zero external coordinates. -/
def restartFourPureNormalCurrentOutputScalarCurve
    (d : RestartFourAlgebraicData)
    (v : RestartFourPhaseCoefficientState) : ℝ → RestartFourState := fun s ↦
  restartFourCurrentIntrinsicRawToScalarState d d.qStar
    (restartFourIntrinsicStateOfPhaseExternal
      (restartFourPureNormalTwoSuccessorPhaseCurve d v s) ![0, 0])

set_option maxHeartbeats 5000000 in
/-- At an arbitrary regular fixed-sheet point, the explicit coefficient-line
input curve has the prescribed pure-normal scalar tangent. -/
theorem restartFourPureNormalCurrentInputParameterCurve_jet_of_regularGerm
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a u : ℝ} {v : RestartFourPhaseCoefficientState}
    (hq : q ∈ restartFourQInterval)
    (hregular : ∀ᶠ qc in nhds
      (q, restartFourPhaseCoefficientBase a),
        RestartFourPhaseOpenTripleData d qc)
    (hv : (fderiv ℝ
      (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a)) v =
        (0, ![u, 0, 0, 0])) :
    HasDerivAt
        (fun s : ℝ ↦
          (q,
            restartFourCurrentIntrinsicRawToScalarState d q
              (restartFourIntrinsicStateOfPhaseExternal
                (restartFourPhaseCoordinateMap d q
                  (restartFourPhaseCoefficientBase a +
                    s • v)) ![0, 0])))
        (0, ![0, u, 0, 0, 0, 0, 0]) 0 ∧
      (q,
          restartFourCurrentIntrinsicRawToScalarState d q
            (restartFourIntrinsicStateOfPhaseExternal
              (restartFourPhaseCoordinateMap d q
                (restartFourPhaseCoefficientBase a))
              ![0, 0])) =
        (q, restartFourAffineFixedSheetState
          (restartFourCriticalB d q) a) := by
  let c₀ := restartFourPhaseCoefficientBase a
  let target : RestartFourPhaseCoefficientState := (0, ![u, 0, 0, 0])
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  have hdata := hd.2.2.2.2.2.1 q hq
  have hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q := hdata.2.2.1
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    restartFourCoreRoot_injective_of_certificate hd hq
  have hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0 := by
    have hbase := (hregular.self_of_nhds).twoStepRegular hd
    have ht := hbase.first.partner_raw_det_ne
    change (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhasePartnerRawWeight d q
        (restartFourPhaseCoefficientBase a).1
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a).2))).det ≠ 0 at ht
    rw [restartFourPhaseCoefficientBase_polynomial] at ht
    simpa only [restartFourPhaseCoefficientBase,
      restartFourPhasePartnerRawWeight_P_eq_weightQ hfactor hcore] using ht
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hlineZero : line 0 = c₀ := by simp [line]
  have hphaseRaw : HasDerivAt
      (fun s ↦ restartFourPhaseCoordinateMap d q (line s))
      ((fderiv ℝ (restartFourPhaseCoordinateMap d q) c₀) v) 0 := by
    exact (restartFourPhaseCoordinateMap_analyticAt_base
      hfactor hcore hdetQ).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hlineZero.symm
  have hphase : HasDerivAt
      (fun s ↦ restartFourPhaseCoordinateMap d q (line s)) target 0 :=
    hphaseRaw.congr_deriv (by
      simpa only [c₀, target] using hv)
  let rawCurve : ℝ → RestartFourState := fun s ↦
    restartFourIntrinsicStateOfPhaseExternal
      (restartFourPhaseCoordinateMap d q (line s)) ![0, 0]
  have hraw : HasDerivAt rawCurve ![0, u, 0, 0, 0, 0, 0] 0 := by
    have ht :=
      hasDerivAt_restartFourIntrinsicStateOfPhaseExternal_zero hphase rfl
    apply ht.congr_deriv
    funext i
    fin_cases i <;> simp [target]
  have hscalar : HasDerivAt
      (fun s ↦ restartFourCurrentIntrinsicRawToScalarState d q
        (restartFourIntrinsicStateOfPhaseExternal
          (restartFourPhaseCoordinateMap d q (line s)) ![0, 0]))
      ![0, u, 0, 0, 0, 0, 0] 0 := by
    have ht := hasDerivAt_restartFourCurrentIntrinsicRawToScalarState
      (d := d) (q := q) hraw rfl
    simpa only [rawCurve] using ht
  have hparameter : HasDerivAt
      (fun s ↦ (q, restartFourCurrentIntrinsicRawToScalarState d q
        (restartFourIntrinsicStateOfPhaseExternal
          (restartFourPhaseCoordinateMap d q (line s)) ![0, 0])))
      (0, ![0, u, 0, 0, 0, 0, 0]) 0 := by
    have hconst : HasDerivAt (fun _ : ℝ ↦ q) 0 0 := hasDerivAt_const 0 q
    exact hconst.prodMk hscalar
  refine ⟨?_, ?_⟩
  · simpa only [c₀, line] using hparameter
  apply Prod.ext
  · rfl
  ·
    have hphaseZero : restartFourPhaseCoordinateMap d q c₀ =
        restartFourPhaseIntrinsicBase d q a := by
      simpa [c₀, restartFourPhaseIntrinsicBase] using
          restartFourPhaseCoordinateMap_base hfactor hcore hdetQ
    change restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourIntrinsicStateOfPhaseExternal
        (restartFourPhaseCoordinateMap d q c₀) ![0, 0]) = _
    rw [hphaseZero]
    have hrawEq : restartFourIntrinsicStateOfPhaseExternal
        (restartFourPhaseIntrinsicBase d q a) ![0, 0] =
      restartFourCurrentIntrinsicScalarToRawState d q
        (restartFourAffineFixedSheetState
          (restartFourCriticalB d q) a) := by
      rw [restartFourCurrentIntrinsicScalarToRawState_fixedSheet]
      rfl
    rw [hrawEq, restartFourCurrentIntrinsicRawToScalarState_scalarToRawState]

set_option maxHeartbeats 5000000 in
/-- Critical-point wrapper for the current input pure-normal curve. -/
theorem restartFourPureNormalCurrentInputParameterCurve_jet
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {u : ℝ} {v : RestartFourPhaseCoefficientState}
    (hv : (fderiv ℝ
      (restartFourPhaseCoordinateMap d d.qStar)
      (restartFourPhaseCoefficientBase (d.alpha d.qStar))) v =
        (0, ![u, 0, 0, 0])) :
    HasDerivAt
        (fun s : ℝ ↦
          (d.qStar,
            restartFourCurrentIntrinsicRawToScalarState d d.qStar
              (restartFourIntrinsicStateOfPhaseExternal
                (restartFourPhaseCoordinateMap d d.qStar
                  (restartFourPhaseCoefficientBase (d.alpha d.qStar) +
                    s • v)) ![0, 0])))
        (0, ![0, u, 0, 0, 0, 0, 0]) 0 ∧
      (d.qStar,
          restartFourCurrentIntrinsicRawToScalarState d d.qStar
            (restartFourIntrinsicStateOfPhaseExternal
              (restartFourPhaseCoordinateMap d d.qStar
                (restartFourPhaseCoefficientBase (d.alpha d.qStar)))
              ![0, 0])) =
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  simpa only [restartFourLeadingEquilibrium,
    restartFourAffineFixedSheetState] using
      (restartFourPureNormalCurrentInputParameterCurve_jet_of_regularGerm
        hd hd.2.2.2.2.2.2.1
          (restartFourPhaseOpenTripleData_eventually hd) hv)

set_option maxHeartbeats 5000000 in
/-- On an arbitrary regular fixed-sheet germ, the returned scalar curve has
the pure-normal shear prescribed by `restartFourKappa`. -/
theorem hasDerivAt_restartFourPureNormalCurrentOutputScalarCurve_of_regularGerm
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a u : ℝ} {v : RestartFourPhaseCoefficientState}
    (hq : q ∈ restartFourQInterval)
    (hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hregular : ∀ᶠ qc in nhds
      (q, restartFourPhaseCoefficientBase a),
        RestartFourPhaseOpenTripleData d qc)
    (hv : (fderiv ℝ
      (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a)) v =
        (0, ![u, 0, 0, 0])) :
    HasDerivAt
      (fun s ↦ restartFourCurrentIntrinsicRawToScalarState d q
        (restartFourIntrinsicStateOfPhaseExternal
          (((restartFourPhaseCoordinateMap d q) ∘ fun t : ℝ ↦
            restartFourPhaseSuccessorState d q
              (restartFourPhaseSuccessorState d q
                (restartFourPhaseCoefficientBase a + t • v))) s) ![0, 0]))
      ![restartFourKappa d q a * u,
        u, 0, 0, 0, 0, 0] 0 := by
  let phaseCurve : ℝ → RestartFourPhaseCoefficientState :=
    (restartFourPhaseCoordinateMap d q) ∘ fun s : ℝ ↦
      restartFourPhaseSuccessorState d q
        (restartFourPhaseSuccessorState d q
          (restartFourPhaseCoefficientBase a + s • v))
  have hphaseJet :=
    hasDerivAt_restartFourPureNormal_twoSuccessorPhase_of_regularGerm
      hd hq hroot_ne hregular hv
  have hphaseRaw : HasDerivAt
      phaseCurve ((fderiv ℝ phaseCurve 0) 1) 0 :=
    hphaseJet.1.hasFDerivAt.hasDerivAt
  have hphase := hphaseRaw.congr_deriv hphaseJet.2
  have hraw :=
    hasDerivAt_restartFourIntrinsicStateOfPhaseExternal_zero hphase rfl
  have hscalarRaw :=
    hasDerivAt_restartFourCurrentIntrinsicRawToScalarState
      (d := d) (q := q) hraw rfl
  have hscalar : HasDerivAt
      (fun s ↦ restartFourCurrentIntrinsicRawToScalarState d q
        (restartFourIntrinsicStateOfPhaseExternal
          (phaseCurve s) ![0, 0]))
      ![restartFourKappa d q a * u,
        u, 0, 0, 0, 0, 0] 0 := by
    apply hscalarRaw.congr_deriv
    funext i
    fin_cases i <;>
      simp [restartFourPureNormalRemainder, restartFourKappa] <;> ring
  exact hscalar

set_option maxHeartbeats 5000000 in
/-- Critical-point wrapper for the returned pure-normal scalar curve. -/
theorem hasDerivAt_restartFourPureNormalCurrentOutputScalarCurve
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {u : ℝ} {v : RestartFourPhaseCoefficientState}
    (hv : (fderiv ℝ
      (restartFourPhaseCoordinateMap d d.qStar)
      (restartFourPhaseCoefficientBase (d.alpha d.qStar))) v =
        (0, ![u, 0, 0, 0])) :
    HasDerivAt
      (fun s ↦ restartFourCurrentIntrinsicRawToScalarState d d.qStar
        (restartFourIntrinsicStateOfPhaseExternal
          (restartFourPureNormalTwoSuccessorPhaseCurve d v s) ![0, 0]))
      ![restartFourKappa d d.qStar (d.alpha d.qStar) * u,
        u, 0, 0, 0, 0, 0] 0 := by
  simpa only [restartFourPureNormalTwoSuccessorPhaseCurve] using
    (hasDerivAt_restartFourPureNormalCurrentOutputScalarCurve_of_regularGerm
      hd hd.2.2.2.2.2.2.1
        (restartFourCoreRoot_ne_alpha_of_certificate
          hd hd.2.2.2.2.2.2.1)
        (restartFourPhaseOpenTripleData_eventually hd) hv)

/-- Along an arbitrary coefficient-line input in the selected joint source,
the current zero-external two-step restriction is eventually the explicit
returned scalar curve. -/
theorem restartFourCurrentZeroExternalTwoStepRestriction_pureNormal_eventuallyEq_of_source
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ}
    (hsource : (q, restartFourPhaseCoefficientBase a) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (v : RestartFourPhaseCoefficientState) :
    (fun s : ℝ ↦
      restartFourCurrentZeroExternalTwoStepRestriction hd
        (q,
          restartFourCurrentIntrinsicRawToScalarState d q
            (restartFourIntrinsicStateOfPhaseExternal
              (restartFourPhaseCoordinateMap d q
                (restartFourPhaseCoefficientBase a +
                  s • v)) ![0, 0]))) =ᶠ[nhds 0]
      fun s ↦ restartFourCurrentIntrinsicRawToScalarState d q
        (restartFourIntrinsicStateOfPhaseExternal
          (((restartFourPhaseCoordinateMap d q) ∘ fun t : ℝ ↦
            restartFourPhaseSuccessorState d q
              (restartFourPhaseSuccessorState d q
                (restartFourPhaseCoefficientBase a + t • v))) s)
          ![0, 0]) := by
  let c₀ := restartFourPhaseCoefficientBase a
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  let phaseIn : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    restartFourPhaseCoordinateMap d q (line s)
  let rawIn : ℝ → RestartFourState := fun s ↦
    restartFourIntrinsicStateOfPhaseExternal (phaseIn s) ![0, 0]
  let scalarIn : ℝ → RestartFourState := fun s ↦
    restartFourCurrentIntrinsicRawToScalarState d q (rawIn s)
  have hinv : ∀ᶠ s in nhds (0 : ℝ),
      restartFourCurrentPhaseCoordinateInverse hd q (phaseIn s) = line s := by
    simpa only [c₀, line, phaseIn] using
      restartFourCurrentPhaseCoordinateInverse_eventually_leftInv_line_of_source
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
  rfl

/-- Critical-point wrapper for the zero-external two-step comparison. -/
theorem restartFourCurrentZeroExternalTwoStepRestriction_pureNormal_eventuallyEq
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (v : RestartFourPhaseCoefficientState) :
    (fun s : ℝ ↦
      restartFourCurrentZeroExternalTwoStepRestriction hd
        (d.qStar,
          restartFourCurrentIntrinsicRawToScalarState d d.qStar
            (restartFourIntrinsicStateOfPhaseExternal
              (restartFourPhaseCoordinateMap d d.qStar
                (restartFourPhaseCoefficientBase (d.alpha d.qStar) +
                  s • v)) ![0, 0]))) =ᶠ[nhds 0]
      fun s ↦ restartFourCurrentIntrinsicRawToScalarState d d.qStar
        (restartFourIntrinsicStateOfPhaseExternal
          (restartFourPureNormalTwoSuccessorPhaseCurve d v s) ![0, 0]) := by
  simpa only [restartFourPureNormalTwoSuccessorPhaseCurve] using
    (restartFourCurrentZeroExternalTwoStepRestriction_pureNormal_eventuallyEq_of_source
      hd (restartFourPhaseCoordinateJointBase_mem_source hd) v)

/-- The zero-external restriction is differentiable at the certified
current-chart base. -/
theorem restartFourCurrentZeroExternalReturnRestriction_differentiableAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    DifferentiableAt ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  let base : RestartFourParameterState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  have hprojectionDiff : DifferentiableAt ℝ
      restartFourCurrentZeroExternalProjection base := by
    unfold restartFourCurrentZeroExternalProjection
    apply differentiableAt_fst.prodMk
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · change DifferentiableAt ℝ (fun qz : RestartFourParameterState ↦ qz.2 0) base
      fun_prop
    · change DifferentiableAt ℝ (fun qz : RestartFourParameterState ↦ qz.2 1) base
      fun_prop
    · change DifferentiableAt ℝ (fun qz : RestartFourParameterState ↦ qz.2 2) base
      fun_prop
    · change DifferentiableAt ℝ (fun qz : RestartFourParameterState ↦ qz.2 3) base
      fun_prop
    · change DifferentiableAt ℝ (fun qz : RestartFourParameterState ↦ qz.2 4) base
      fun_prop
    · change DifferentiableAt ℝ (fun _ : RestartFourParameterState ↦ (0 : ℝ)) base
      fun_prop
    · change DifferentiableAt ℝ (fun _ : RestartFourParameterState ↦ (0 : ℝ)) base
      fun_prop
  have hreturnDiff : DifferentiableAt ℝ
      (fun qz : RestartFourParameterState ↦
        restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2)
      (restartFourCurrentZeroExternalProjection base) := by
    rw [show restartFourCurrentZeroExternalProjection base = base by
      simpa only [base] using restartFourCurrentZeroExternalProjection_base d]
    simpa only [base] using
      (restartFourCurrentCertifiedIntrinsicScalarReturn_joint_analyticAt
        hd).differentiableAt
  change DifferentiableAt ℝ
    ((fun qz : RestartFourParameterState ↦
        restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2) ∘
      restartFourCurrentZeroExternalProjection) base
  exact hreturnDiff.comp base hprojectionDiff

/-- On a fixed-sheet tangent, the zero-external restriction returns the
recovery-root and three tangent coordinates unchanged. -/
theorem restartFourCurrentZeroExternalReturnRestriction_fderiv_fixedSheet
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (dq da db₀ db₁ db₂ : ℝ) :
    (fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar))
        (dq, ![da, 0, db₀, db₁, db₂, 0, 0]) =
      ![da, 0, db₀, db₁, db₂, 0, 0] := by
  let base : RestartFourParameterState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  let direction : RestartFourParameterState :=
    (dq, ![da, 0, db₀, db₁, db₂, 0, 0])
  let returned : RestartFourState := ![da, 0, db₀, db₁, db₂, 0, 0]
  let line : ℝ → RestartFourParameterState := fun s ↦ base + s • direction
  have hline : HasDerivAt line direction 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const direction).const_add base
  have hlineZero : line 0 = base := by simp [line]
  have hlineTendsto : Tendsto line (nhds 0) (nhds base) := by
    have ht := hline.continuousAt.tendsto
    rw [hlineZero] at ht
    exact ht
  have hzeroProjection (s : ℝ) :
      restartFourCurrentZeroExternalProjection (line s) = line s := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [restartFourCurrentZeroExternalProjection, line, base, direction,
          restartFourLeadingEquilibrium]
  have hfixedProjection (s : ℝ) :
      restartFourCurrentFixedSheetProjection (line s) = line s := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [restartFourCurrentFixedSheetProjection, line, base, direction,
          restartFourLeadingEquilibrium]
  have hzeroFixed :
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd (line s))
        =ᶠ[nhds 0]
      fun s ↦ restartFourCurrentCertifiedIntrinsicFixedSheetRestriction
        d hd (line s) := by
    filter_upwards [] with s
    unfold restartFourCurrentZeroExternalReturnRestriction
    unfold restartFourCurrentCertifiedIntrinsicFixedSheetRestriction
    rw [hzeroProjection, hfixedProjection]
  have hfixedState :
      (fun s ↦ restartFourCurrentCertifiedIntrinsicFixedSheetRestriction
        d hd (line s)) =ᶠ[nhds 0]
      fun s ↦ restartFourCurrentFixedSheetStateProjection (line s) :=
    hlineTendsto.eventually
      (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction_eventuallyEq hd)
  have hzeroState :
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd (line s))
        =ᶠ[nhds 0]
      fun s ↦ restartFourCurrentFixedSheetStateProjection (line s) :=
    hzeroFixed.trans hfixedState
  have hstateRaw :=
    (restartFourCurrentFixedSheetStateProjection_hasFDerivAt (line 0)).comp_hasDerivAt
      0 hline
  have hstate : HasDerivAt
      (fun s ↦ restartFourCurrentFixedSheetStateProjection (line s)) returned 0 := by
    change HasDerivAt
      (fun s ↦ restartFourCurrentFixedSheetStateProjection (line s))
      (restartFourCurrentFixedSheetStateProjectionCLM direction) 0 at hstateRaw
    apply hstateRaw.congr_deriv
    funext i
    fin_cases i <;>
      simp [restartFourCurrentFixedSheetStateProjectionCLM_apply,
        restartFourCurrentFixedSheetStateProjection,
        restartFourCurrentFixedSheetProjection, direction, returned]
  have hzeroReturned : HasDerivAt
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd (line s))
      returned 0 := hstate.congr_of_eventuallyEq hzeroState
  have hzeroDiff : DifferentiableAt ℝ
      (restartFourCurrentZeroExternalReturnRestriction hd) base := by
    simpa only [base] using
      restartFourCurrentZeroExternalReturnRestriction_differentiableAt hd
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd (line s))
      ((fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd) base)
        direction) 0 :=
    hzeroDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hlineZero.symm
  have hunique := hchain.unique hzeroReturned
  simpa only [base, direction, returned] using hunique

set_option maxHeartbeats 6000000 in
/-- On an arbitrary regular fixed-sheet germ in the selected current chart,
the zero-external return has the pure-normal column. -/
theorem restartFourCurrentZeroExternalReturnRestriction_fderiv_pureNormal_of_regularGerm
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hregular : ∀ᶠ qc in nhds
      (q, restartFourPhaseCoefficientBase a),
        RestartFourPhaseOpenTripleData d qc)
    (hsource : (q, restartFourPhaseCoefficientBase a) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (hreturnDiff : DifferentiableAt ℝ
      (restartFourCurrentZeroExternalReturnRestriction hd)
      (q, restartFourAffineFixedSheetState
        (restartFourCriticalB d q) a))
    (u : ℝ) :
    (fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
      (q, restartFourAffineFixedSheetState
        (restartFourCriticalB d q) a))
        (0, ![0, u, 0, 0, 0, 0, 0]) =
      ![restartFourKappa d q a * u,
        u, 0, 0, 0, 0, 0] := by
  let c₀ := restartFourPhaseCoefficientBase a
  have hdata := hd.2.2.2.2.2.1 q hq
  have hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q := hdata.2.2.1
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    restartFourCoreRoot_injective_of_certificate hd hq
  have hbaseRegular := (hregular.self_of_nhds).twoStepRegular hd
  have hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0 := by
    have ht := hbaseRegular.first.partner_raw_det_ne
    change (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhasePartnerRawWeight d q
        (restartFourPhaseCoefficientBase a).1
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a).2))).det ≠ 0 at ht
    rw [restartFourPhaseCoefficientBase_polynomial] at ht
    simpa only [restartFourPhaseCoefficientBase,
      restartFourPhasePartnerRawWeight_P_eq_weightQ hfactor hcore] using ht
  let target : RestartFourPhaseCoefficientState := (0, ![u, 0, 0, 0])
  let L := restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ
  let v : RestartFourPhaseCoefficientState := L.symm target
  have hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q) c₀) v =
      target := by
    rw [← restartFourPhaseCoordinateLinearEquiv_toContinuousLinearMap
      hq hfactor hcore hdetQ]
    simp [L, v]
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  let phaseIn : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    restartFourPhaseCoordinateMap d q (line s)
  let rawIn : ℝ → RestartFourState := fun s ↦
    restartFourIntrinsicStateOfPhaseExternal (phaseIn s) ![0, 0]
  let scalarIn : ℝ → RestartFourState := fun s ↦
    restartFourCurrentIntrinsicRawToScalarState d q (rawIn s)
  let parameterCurve : ℝ → RestartFourParameterState := fun s ↦
    (q, scalarIn s)
  let phaseOut : ℝ → RestartFourPhaseCoefficientState :=
    (restartFourPhaseCoordinateMap d q) ∘ fun s : ℝ ↦
      restartFourPhaseSuccessorState d q
        (restartFourPhaseSuccessorState d q (c₀ + s • v))
  let outputCurve : ℝ → RestartFourState := fun s ↦
    restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourIntrinsicStateOfPhaseExternal (phaseOut s) ![0, 0])
  let base : RestartFourParameterState :=
    (q, restartFourAffineFixedSheetState (restartFourCriticalB d q) a)
  let direction : RestartFourParameterState :=
    (0, ![0, u, 0, 0, 0, 0, 0])
  let returned : RestartFourState :=
    ![restartFourKappa d q a * u, u, 0, 0, 0, 0, 0]
  have hinputJet :=
    restartFourPureNormalCurrentInputParameterCurve_jet_of_regularGerm
      hd hq hregular (u := u) (v := v) (by
        simpa only [c₀, target] using hv)
  have hinput : HasDerivAt parameterCurve direction 0 := by
    simpa only [parameterCurve, scalarIn, rawIn, phaseIn, line,
      direction, c₀] using hinputJet.1
  have hinputZero : parameterCurve 0 = base := by
    simpa only [parameterCurve, scalarIn, rawIn, phaseIn, line,
      base, c₀, zero_smul, add_zero] using hinputJet.2
  have houtput : HasDerivAt outputCurve returned 0 := by
    simpa only [outputCurve, phaseOut, returned, c₀] using
      (hasDerivAt_restartFourPureNormalCurrentOutputScalarCurve_of_regularGerm
        hd hq hroot_ne hregular (u := u) (v := v) (by
          simpa only [c₀, target] using hv))
  have hlineZero : line 0 = c₀ := by simp [line]
  have hlineDeriv : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hjointLine : Tendsto (fun s ↦ (q, line s)) (nhds 0)
      (nhds (q, c₀)) := by
    have hconst : ContinuousAt (fun _ : ℝ ↦ q) 0 := continuousAt_const
    have ht := (hconst.prodMk hlineDeriv.continuousAt).tendsto
    simpa only [hlineZero] using ht
  have eregular : ∀ᶠ s in nhds (0 : ℝ),
      RestartFourPhaseOpenTripleData d (q, line s) :=
    hjointLine.eventually (by simpa only [c₀] using hregular)
  have hinv : ∀ᶠ s in nhds (0 : ℝ),
      restartFourCurrentPhaseCoordinateInverse hd q (phaseIn s) = line s := by
    simpa only [phaseIn, line, c₀] using
      restartFourCurrentPhaseCoordinateInverse_eventually_leftInv_line_of_source
        hd hsource v
  have hprojection (s : ℝ) :
      restartFourCurrentZeroExternalProjection (parameterCurve s) =
        parameterCurve s := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [restartFourCurrentZeroExternalProjection, parameterCurve,
          scalarIn, rawIn, restartFourCurrentIntrinsicRawToScalarState,
          restartFourIntrinsicStateOfPhaseExternal]
  have hactualTwoStep :
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterCurve s)) =ᶠ[nhds 0]
      fun s ↦ restartFourCurrentZeroExternalTwoStepRestriction hd
        (parameterCurve s) := by
    filter_upwards [eregular, hinv] with s hs hsInv
    have htwo : RestartFourPhaseTwoStepRegularData d
        (q, restartFourCurrentPhaseCoordinateInverse hd q (phaseIn s)) := by
      rw [hsInv]
      exact hs.twoStepRegular hd
    unfold restartFourCurrentZeroExternalReturnRestriction
    unfold restartFourCurrentZeroExternalTwoStepRestriction
    rw [hprojection]
    have hz5 : scalarIn s 5 = 0 := by
      simp [scalarIn, rawIn, restartFourCurrentIntrinsicRawToScalarState,
        restartFourIntrinsicStateOfPhaseExternal]
    have hz6 : scalarIn s 6 = 0 := by
      simp [scalarIn, rawIn, restartFourCurrentIntrinsicRawToScalarState,
        restartFourIntrinsicStateOfPhaseExternal]
    have ht := restartFourCurrentCertifiedIntrinsicScalarReturn_eq_twoStep
      (d := d) hd (q := q) (z := scalarIn s) hz5 hz6 (by
        simpa only [scalarIn, rawIn,
          restartFourCurrentIntrinsicScalarToRawState_rawToScalarState,
          restartFourIntrinsicPhaseState_stateOfPhaseExternal,
          phaseIn] using htwo)
    simpa only [parameterCurve, Prod.fst, Prod.snd,
      restartFourCurrentIntrinsicTwoStepScalarReturn] using ht
  have htwoStepOutput :
      (fun s ↦ restartFourCurrentZeroExternalTwoStepRestriction hd
        (parameterCurve s)) =ᶠ[nhds 0] outputCurve := by
    simpa only [parameterCurve, scalarIn, rawIn, phaseIn, line,
      outputCurve, phaseOut, c₀] using
      restartFourCurrentZeroExternalTwoStepRestriction_pureNormal_eventuallyEq_of_source
        hd hsource v
  have hactualOutput :
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterCurve s)) =ᶠ[nhds 0] outputCurve :=
    hactualTwoStep.trans htwoStepOutput
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterCurve s))
      ((fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd) base)
        direction) 0 := by
    exact hreturnDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hinput hinputZero.symm
  have hchainReturned : HasDerivAt
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterCurve s)) returned 0 :=
    houtput.congr_of_eventuallyEq hactualOutput
  have hunique := hchain.unique hchainReturned
  simpa only [base, direction, returned] using hunique

set_option maxHeartbeats 6000000 in
/-- The zero-external current return has the advertised pure-normal
column: the normal coordinate is returned unchanged and shears the recovery
root by `restartFourKappa`. -/
theorem restartFourCurrentZeroExternalReturnRestriction_fderiv_pureNormal
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (u : ℝ) :
    (fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar))
        (0, ![0, u, 0, 0, 0, 0, 0]) =
      ![restartFourKappa d d.qStar (d.alpha d.qStar) * u,
        u, 0, 0, 0, 0, 0] := by
  let q := d.qStar
  let a := d.alpha q
  let c₀ := restartFourPhaseCoefficientBase a
  have hq : q ∈ restartFourQInterval := by
    simpa only [q] using hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q hq
  have hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q := hdata.2.2.1
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    restartFourCoreRoot_injective_of_certificate hd hq
  have hdetQ :=
    restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  let target : RestartFourPhaseCoefficientState := (0, ![u, 0, 0, 0])
  let L := restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ
  let v : RestartFourPhaseCoefficientState := L.symm target
  have hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q) c₀) v =
      target := by
    rw [← restartFourPhaseCoordinateLinearEquiv_toContinuousLinearMap
      hq hfactor hcore hdetQ]
    simp [L, v]
  let parameterCurve : ℝ → RestartFourParameterState := fun s ↦
    (q, restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourIntrinsicStateOfPhaseExternal
        (restartFourPhaseCoordinateMap d q (c₀ + s • v)) ![0, 0]))
  let outputCurve : ℝ → RestartFourState := fun s ↦
    restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourIntrinsicStateOfPhaseExternal
        (restartFourPureNormalTwoSuccessorPhaseCurve d v s) ![0, 0])
  let base : RestartFourParameterState :=
    (q, restartFourLeadingEquilibrium d q)
  let direction : RestartFourParameterState :=
    (0, ![0, u, 0, 0, 0, 0, 0])
  let returned : RestartFourState :=
    ![restartFourKappa d q a * u, u, 0, 0, 0, 0, 0]
  have hinputJet := restartFourPureNormalCurrentInputParameterCurve_jet hd
    (u := u) (v := v) (by
      simpa only [q, a, c₀, target] using hv)
  have hinput : HasDerivAt parameterCurve direction 0 := by
    simpa only [parameterCurve, direction, q, a, c₀] using hinputJet.1
  have hinputZero : parameterCurve 0 = base := by
    simpa only [parameterCurve, base, q, a, c₀, zero_smul, add_zero] using
      hinputJet.2
  have houtput : HasDerivAt outputCurve returned 0 := by
    simpa only [outputCurve, returned, q, a] using
      (hasDerivAt_restartFourPureNormalCurrentOutputScalarCurve hd
        (u := u) (v := v) (by
          simpa only [q, a, c₀, target] using hv))
  have hparameterTendsto : Tendsto parameterCurve (nhds 0) (nhds base) := by
    have ht := hinput.continuousAt.tendsto
    rw [hinputZero] at ht
    exact ht
  have hactualTwoStep :
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterCurve s)) =ᶠ[nhds 0]
      fun s ↦ restartFourCurrentZeroExternalTwoStepRestriction hd
        (parameterCurve s) :=
    hparameterTendsto.eventually
      (restartFourCurrentZeroExternalReturnRestriction_eventuallyEq_twoStep hd)
  have htwoStepOutput :
      (fun s ↦ restartFourCurrentZeroExternalTwoStepRestriction hd
        (parameterCurve s)) =ᶠ[nhds 0] outputCurve := by
    simpa only [parameterCurve, outputCurve, q, a, c₀] using
      restartFourCurrentZeroExternalTwoStepRestriction_pureNormal_eventuallyEq
        hd v
  have hactualOutput :
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterCurve s)) =ᶠ[nhds 0] outputCurve :=
    hactualTwoStep.trans htwoStepOutput
  have hactualDiff : DifferentiableAt ℝ
      (restartFourCurrentZeroExternalReturnRestriction hd) base := by
    simpa only [base, q] using
      restartFourCurrentZeroExternalReturnRestriction_differentiableAt hd
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterCurve s))
      ((fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd) base)
        direction) 0 := by
    exact hactualDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hinput hinputZero.symm
  have hchainReturned : HasDerivAt
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd
        (parameterCurve s)) returned 0 :=
    houtput.congr_of_eventuallyEq hactualOutput
  have hunique := hchain.unique hchainReturned
  simpa only [base, direction, returned, q, a] using hunique

/-- Complete first jet of the current return on the zero-external
face. The spectral-parameter tangent disappears in the moving chart. -/
theorem restartFourCurrentZeroExternalReturnRestriction_fderiv_apply
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (dq da u db₀ db₁ db₂ : ℝ) :
    (fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar))
        (dq, ![da, u, db₀, db₁, db₂, 0, 0]) =
      ![da + restartFourKappa d d.qStar (d.alpha d.qStar) * u,
        u, db₀, db₁, db₂, 0, 0] := by
  let L := fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  let tangent : RestartFourParameterState :=
    (dq, ![da, 0, db₀, db₁, db₂, 0, 0])
  let normal : RestartFourParameterState :=
    (0, ![0, u, 0, 0, 0, 0, 0])
  have hdecomp :
      (dq, ![da, u, db₀, db₁, db₂, 0, 0]) = tangent + normal := by
    apply Prod.ext
    · simp [tangent, normal]
    · funext i
      fin_cases i <;> simp [tangent, normal]
  have htangent : L tangent = ![da, 0, db₀, db₁, db₂, 0, 0] := by
    simpa only [L, tangent] using
      restartFourCurrentZeroExternalReturnRestriction_fderiv_fixedSheet
        hd dq da db₀ db₁ db₂
  have hnormal : L normal =
      ![restartFourKappa d d.qStar (d.alpha d.qStar) * u,
        u, 0, 0, 0, 0, 0] := by
    simpa only [L, normal] using
      restartFourCurrentZeroExternalReturnRestriction_fderiv_pureNormal hd u
  rw [hdecomp, map_add, htangent, hnormal]
  funext i
  fin_cases i <;> simp

end

end ProofProject
