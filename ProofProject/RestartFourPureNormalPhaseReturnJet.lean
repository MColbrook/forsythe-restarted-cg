module

public import ProofProject.RestartFourPureNormalReturnedCoefficientJet

@[expose] public section


/-!
# The pure-normal return in intrinsic phase coordinates

The coefficient-state shear is transported through the phase chart.
The only additional input is the exact fixed-sheet fact that changing the
recovery root while retaining `P` changes only the displayed root coordinate.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000 in
/-- On a regular fixed-sheet germ, the phase-coordinate derivative sends the
coefficient recovery-root direction to the identical phase recovery-root
direction. -/
theorem restartFourPhaseCoordinateMap_fderiv_rootOnly_of_regularGerm
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (hregular : ∀ᶠ qc in nhds
      (q, restartFourPhaseCoefficientBase a),
        RestartFourPhaseOpenTripleData d qc)
    (k : ℝ) :
    (fderiv ℝ (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a))
        (k, (0 : Fin 4 → ℝ)) =
      (k, (0 : Fin 4 → ℝ)) := by
  let c₀ := restartFourPhaseCoefficientBase a
  let phi := restartFourPhaseCoordinateMap d q
  let rootLine : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    restartFourPhaseCoefficientBase (k * s + a)
  let target : RestartFourPhaseCoefficientState :=
    (k, (0 : Fin 4 → ℝ))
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
  have hrootScalar :=
    (hasDerivAt_const_mul (x := (0 : ℝ)) k).add_const a
  have hcoeffConst : HasDerivAt
      (fun _ : ℝ ↦ (restartFourPhaseCoefficientBase a).2)
      (0 : Fin 4 → ℝ) 0 := hasDerivAt_const 0 _
  have hrootLine : HasDerivAt rootLine target 0 := by
    simpa only [rootLine, target, restartFourPhaseCoefficientBase] using
      hrootScalar.prodMk hcoeffConst
  have hrootLineZero : rootLine 0 = c₀ := by
    simp [rootLine, c₀]
  have hphiAnalytic : AnalyticAt ℝ phi c₀ := by
    simpa only [phi, c₀] using
      (restartFourPhaseCoordinateMap_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hphiRoot : HasDerivAt (phi ∘ rootLine)
      ((fderiv ℝ phi c₀) target) 0 := by
    exact hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hrootLine hrootLineZero.symm
  have hjoint : Tendsto (fun s ↦ (q, rootLine s)) (nhds 0)
      (nhds (q, c₀)) := by
    have hconstq : ContinuousAt (fun _ : ℝ ↦ q) 0 := continuousAt_const
    have ht := (hconstq.prodMk hrootLine.continuousAt).tendsto
    change Tendsto (fun s : ℝ ↦ (q, rootLine s)) (nhds 0)
      (nhds (q, rootLine 0)) at ht
    rw [hrootLineZero] at ht
    exact ht
  have eregular : ∀ᶠ s in nhds (0 : ℝ),
      RestartFourPhaseOpenTripleData d (q, rootLine s) :=
    hjoint.eventually (by simpa only [c₀] using hregular)
  let fixedCoordinates : Fin 4 → ℝ :=
    ![0, restartFourC, (restartFourH d q).coeff 0,
      (restartFourH d q).coeff 1]
  let explicit : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    (k * s + a, fixedCoordinates)
  have ephi : (phi ∘ rootLine) =ᶠ[nhds 0] explicit := by
    filter_upwards [eregular] with s hs
    have hdetRaw :
        (finiteMomentGram 4 (restartFourCoreRoot d q)
          (restartFourPhasePartnerRawWeight d q (k * s + a)
            restartFourP)).det ≠ 0 := by
      have ht := hs.first.partnerRawDet
      change (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhasePartnerRawWeight d q
          (restartFourPhaseCoefficientBase (k * s + a)).1
          (generalMonicPolynomial 4
            (restartFourPhaseCoefficientBase (k * s + a)).2))).det ≠ 0 at ht
      rw [restartFourPhaseCoefficientBase_polynomial] at ht
      simpa only [restartFourPhaseCoefficientBase] using ht
    have hdetQs :
        (finiteMomentGram 4 (restartFourCoreRoot d q)
          (restartFourWeightQ d q (k * s + a))).det ≠ 0 := by
      rw [← restartFourPhasePartnerRawWeight_P_eq_weightQ
        (d := d) (q := q) (a := k * s + a) hfactor hcore]
      exact hdetRaw
    simpa only [Function.comp_apply, phi, rootLine, explicit,
      fixedCoordinates] using
        (restartFourPhaseCoordinateMap_base
          (d := d) (q := q) (a := k * s + a)
            hfactor hcore hdetQs)
  have hexplicit : HasDerivAt explicit target 0 := by
    have hfixed : HasDerivAt (fun _ : ℝ ↦ fixedCoordinates)
        (0 : Fin 4 → ℝ) 0 := hasDerivAt_const 0 _
    simpa only [explicit, target] using hrootScalar.prodMk hfixed
  have hphiRootExplicit : HasDerivAt (phi ∘ rootLine) target 0 :=
    hexplicit.congr_of_eventuallyEq ephi
  have hderiv := hphiRoot.unique hphiRootExplicit
  simpa only [phi, c₀, target] using hderiv

/-- Critical-point wrapper for the general recovery-root column. -/
theorem restartFourPhaseCoordinateMap_fderiv_rootOnly
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (k : ℝ) :
    (fderiv ℝ (restartFourPhaseCoordinateMap d d.qStar)
      (restartFourPhaseCoefficientBase (d.alpha d.qStar)))
        (k, (0 : Fin 4 → ℝ)) =
      (k, (0 : Fin 4 → ℝ)) := by
  exact restartFourPhaseCoordinateMap_fderiv_rootOnly_of_regularGerm
    hd hd.2.2.2.2.2.2.1
      (restartFourPhaseOpenTripleData_eventually hd) k

/-- The affine coefficient slice used to read the pure-normal two-successor
phase derivative. -/
def restartFourPureNormalTwoSuccessorPhaseCurve
    (d : RestartFourAlgebraicData)
    (v : RestartFourPhaseCoefficientState) :
    ℝ → RestartFourPhaseCoefficientState :=
  (restartFourPhaseCoordinateMap d d.qStar) ∘
    fun s : ℝ ↦ restartFourPhaseSuccessorState d d.qStar
      (restartFourPhaseSuccessorState d d.qStar
        (restartFourPhaseCoefficientBase (d.alpha d.qStar) + s • v))

set_option maxHeartbeats 6000000 in
/-- Pure intrinsic-normal return jet in the five phase coordinates on an
arbitrary regular fixed-sheet germ. -/
theorem hasDerivAt_restartFourPureNormal_twoSuccessorPhase_of_regularGerm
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
    DifferentiableAt ℝ
        ((restartFourPhaseCoordinateMap d q) ∘ fun s : ℝ ↦
          restartFourPhaseSuccessorState d q
            (restartFourPhaseSuccessorState d q
              (restartFourPhaseCoefficientBase a + s • v))) 0 ∧
      (fderiv ℝ ((restartFourPhaseCoordinateMap d q) ∘
        fun s : ℝ ↦ restartFourPhaseSuccessorState d q
          (restartFourPhaseSuccessorState d q
            (restartFourPhaseCoefficientBase a + s • v))) 0) 1 =
        (2 * restartFourPureNormalRemainder d q a u / restartFourC,
          ![u, 0, 0, 0]) := by
  let c₀ := restartFourPhaseCoefficientBase a
  let phi := restartFourPhaseCoordinateMap d q
  let rho := restartFourPureNormalRemainder d q a u
  let k := 2 * rho / restartFourC
  let returnCoeff : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    restartFourPhaseSuccessorState d q
      (restartFourPhaseSuccessorState d q (c₀ + s • v))
  have hdata := hd.2.2.2.2.2.1 q hq
  have hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q := hdata.2.2.1
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    restartFourCoreRoot_injective_of_certificate hd hq
  have hbase := (hregular.self_of_nhds).twoStepRegular hd
  have hweightP : restartFourPhaseCoefficientChartToWeight d q
      (restartFourPhaseCoefficientBase a) = restartFourWeightP d q a := by
    change restartFourPhaseCoefficientWeight d q a
      (generalMonicPolynomial 4
        (restartFourPhaseCoefficientBase a).2) = _
    rw [restartFourPhaseCoefficientBase_polynomial]
    exact (restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).2
  have hdetP :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a)).det ≠ 0 := by
    have ht := hbase.first.incoming_weight_det_ne
    change (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseCoefficientBase a))).det ≠ 0 at ht
    simpa only [hweightP] using ht
  have hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0 := by
    have ht := hbase.first.partner_raw_det_ne
    change (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhasePartnerRawWeight d q
        (restartFourPhaseCoefficientBase a).1
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a).2))).det ≠ 0 at ht
    rw [restartFourPhaseCoefficientBase_polynomial] at ht
    simpa only [restartFourPhaseCoefficientBase,
      restartFourPhasePartnerRawWeight_P_eq_weightQ hfactor hcore] using ht
  have hcoeff : HasDerivAt returnCoeff (k, v.2) 0 := by
    simpa only [returnCoeff, c₀, k, rho] using
      (hasDerivAt_restartFourPureNormal_twoSuccessorState_of_regularGerm
        hd hq hroot_ne hregular hv)
  have hsuccessorP : restartFourPhaseSuccessorState d q c₀ =
      restartFourPhaseCoefficientQState q a := by
    simpa only [c₀] using
      (restartFourPhaseSuccessorState_base_eq_QState
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hsuccessorQ : restartFourPhaseSuccessorState d q
      (restartFourPhaseCoefficientQState q a) = c₀ := by
    simpa only [c₀] using
      (restartFourPhaseSuccessorState_QState_eq_base
        (d := d) (q := q) (a := a) hfactor hcore hdetP)
  have hreturnZero : returnCoeff 0 = c₀ := by
    dsimp only [returnCoeff]
    rw [zero_smul, add_zero, hsuccessorP, hsuccessorQ]
  have hphiAnalytic : AnalyticAt ℝ phi c₀ := by
    simpa only [phi, c₀] using
      (restartFourPhaseCoordinateMap_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hcomposed : HasDerivAt (phi ∘ returnCoeff)
      ((fderiv ℝ phi c₀) (k, v.2)) 0 := by
    exact hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcoeff hreturnZero.symm
  let rootDirection : RestartFourPhaseCoefficientState :=
    (k, (0 : Fin 4 → ℝ))
  have hroot : (fderiv ℝ phi c₀) rootDirection = rootDirection := by
    simpa only [phi, c₀, rootDirection] using
      restartFourPhaseCoordinateMap_fderiv_rootOnly_of_regularGerm
        hd hq hregular k
  have hva : v.1 = 0 := by
    exact (restartFourPhaseCoordinateMap_fderiv_pureNormal_split
      (d := d) (q := q) (a := a) (u := u)
        hfactor hcore hdetQ (by simpa only [phi, c₀] using hv)).1
  have hdecomp : (k, v.2) = v + rootDirection := by
    apply Prod.ext
    · simp [rootDirection, hva]
    · simp [rootDirection]
  have hout : (fderiv ℝ phi c₀) (k, v.2) =
      (k, ![u, 0, 0, 0]) := by
    rw [hdecomp, map_add, hroot]
    rw [show (fderiv ℝ phi c₀) v = (0, ![u, 0, 0, 0]) by
      simpa only [phi, c₀] using hv]
    apply Prod.ext
    · simp [rootDirection]
    · funext j
      fin_cases j <;> simp [rootDirection]
  have hresult := hcomposed.congr_deriv hout
  have hf := hresult.hasFDerivAt.fderiv
  have happ := congrArg (fun L : ℝ →L[ℝ]
      RestartFourPhaseCoefficientState ↦ L 1) hf
  constructor
  · simpa only [phi, returnCoeff, c₀] using hresult.differentiableAt
  · simpa only [phi, returnCoeff, c₀, k, rho,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using happ

set_option maxHeartbeats 6000000 in
/-- Critical-point wrapper for the pure intrinsic-normal phase jet. -/
theorem hasDerivAt_restartFourPureNormal_twoSuccessorPhase
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {u : ℝ} {v : RestartFourPhaseCoefficientState}
    (hv : (fderiv ℝ
      (restartFourPhaseCoordinateMap d d.qStar)
      (restartFourPhaseCoefficientBase (d.alpha d.qStar))) v =
        (0, ![u, 0, 0, 0])) :
    DifferentiableAt ℝ
        (restartFourPureNormalTwoSuccessorPhaseCurve d v) 0 ∧
      (fderiv ℝ (restartFourPureNormalTwoSuccessorPhaseCurve d v) 0) 1 =
        (2 * restartFourPureNormalRemainder d d.qStar
            (d.alpha d.qStar) u / restartFourC,
          ![u, 0, 0, 0]) := by
  simpa only [restartFourPureNormalTwoSuccessorPhaseCurve] using
    (hasDerivAt_restartFourPureNormal_twoSuccessorPhase_of_regularGerm
      hd hd.2.2.2.2.2.2.1
        (restartFourCoreRoot_ne_alpha_of_certificate
          hd hd.2.2.2.2.2.2.1)
        (restartFourPhaseOpenTripleData_eventually hd) hv)

end

end ProofProject
