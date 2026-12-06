module

public import ProofProject.RestartFourPhaseFullDifferential
public import ProofProject.RestartFourPhaseOpenAnalyticPackage

@[expose] public section


/-!
# Pure normal variations at a restart-four phase
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 6000000

/-- The partner lower coefficients are analytic at every regular phase
state (with the spectral parameter fixed). -/
theorem restartFourPhasePartnerLowerCoefficients_analyticAt_of_stepRegular
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hstep : RestartFourPhaseStepRegular d q c) :
    AnalyticAt ℝ (restartFourPhasePartnerLowerCoefficients d q) c := by
  let p : RestartFourParameterCoefficientState := (q, c)
  let insert : RestartFourPhaseCoefficientState →
      RestartFourParameterCoefficientState := fun x ↦ (q, x)
  have hinsert : AnalyticAt ℝ insert c := analyticAt_const.prod analyticAt_id
  have hrootJoint (i : Fin 6) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p := by
    change AnalyticAt ℝ
      ((fun q' : ℝ ↦ restartFourCoreRoot d q' i) ∘
        fun qc : RestartFourParameterCoefficientState ↦ qc.1) p
    exact (hroot i).comp analyticAt_fst
  have hraw := restartFourPhaseRawAnalyticData_of_regular hrootJoint hstep
  have hpartner := restartFourPhasePartnerAnalyticData_of_regular
    hrootJoint hstep hraw
  apply AnalyticAt.pi
  intro j
  simpa [Function.comp_def, insert, restartFourPhasePartnerLowerCoefficients,
    restartFourPhasePartnerPolynomial, canonicalMonicPolynomial] using
      ((hpartner.coeff (j : ℕ)).comp hinsert)

/-- The coefficient-to-factor map is analytic at every regular phase state
with fixed spectral parameter. -/
theorem restartFourPhaseCoordinateMap_analyticAt_of_stepRegular
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hstep : RestartFourPhaseStepRegular d q c) :
    AnalyticAt ℝ (restartFourPhaseCoordinateMap d q) c := by
  let p : RestartFourParameterCoefficientState := (q, c)
  let insert : RestartFourPhaseCoefficientState →
      RestartFourParameterCoefficientState := fun x ↦ (q, x)
  have hinsert : AnalyticAt ℝ insert c := analyticAt_const.prod analyticAt_id
  have hrootJoint (i : Fin 6) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p := by
    change AnalyticAt ℝ
      ((fun q' : ℝ ↦ restartFourCoreRoot d q' i) ∘
        fun qc : RestartFourParameterCoefficientState ↦ qc.1) p
    exact (hroot i).comp analyticAt_fst
  have hraw := restartFourPhaseRawAnalyticData_of_regular hrootJoint hstep
  have hpartner := restartFourPhasePartnerAnalyticData_of_regular
    hrootJoint hstep hraw
  have hcoeff := restartFourPhaseFactorCoefficientAnalyticData_of_regular
    hrootJoint hpartner
  have hexplicitC : restartFourPhaseExplicitFactorC d p ≠ 0 := by
    rw [restartFourPhaseExplicitFactorC_eq_factorC hcore
      (by simpa [restartFourPhaseIncomingEval] using hstep.incoming_eval_ne)
      (by simpa [restartFourPhasePartnerRawDet] using
        hstep.partner_raw_det_ne)]
    exact hstep.factorC_ne
  have hfactor := restartFourPhaseFactorAnalyticData_of_regular
    hrootJoint hpartner hexplicitC
  have ha : AnalyticAt ℝ
      (fun x : RestartFourPhaseCoefficientState ↦ x.1) c := analyticAt_fst
  have hq2 : AnalyticAt ℝ
      (fun x ↦ restartFourPhaseExplicitQ2 d q x.1
        (generalMonicPolynomial 4 x.2)
        (restartFourPhasePartnerPolynomial d q x.1
          (generalMonicPolynomial 4 x.2))) c := by
    change AnalyticAt ℝ
      ((fun qc : RestartFourParameterCoefficientState ↦
        restartFourPhaseExplicitQ2 d qc.1 qc.2.1
          (generalMonicPolynomial 4 qc.2.2)
          (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
            (generalMonicPolynomial 4 qc.2.2))) ∘ insert) c
    exact hcoeff.q2.comp hinsert
  have hq1 : AnalyticAt ℝ
      (fun x ↦ restartFourPhaseExplicitQ1 d q x.1
        (generalMonicPolynomial 4 x.2)
        (restartFourPhasePartnerPolynomial d q x.1
          (generalMonicPolynomial 4 x.2))) c := by
    change AnalyticAt ℝ
      ((fun qc : RestartFourParameterCoefficientState ↦
        restartFourPhaseExplicitQ1 d qc.1 qc.2.1
          (generalMonicPolynomial 4 qc.2.2)
          (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
            (generalMonicPolynomial 4 qc.2.2))) ∘ insert) c
    exact hcoeff.q1.comp hinsert
  have hq0 : AnalyticAt ℝ
      (fun x ↦ restartFourPhaseExplicitQ0 d q x.1
        (generalMonicPolynomial 4 x.2)
        (restartFourPhasePartnerPolynomial d q x.1
          (generalMonicPolynomial 4 x.2))) c := by
    change AnalyticAt ℝ
      ((fun qc : RestartFourParameterCoefficientState ↦
        restartFourPhaseExplicitQ0 d qc.1 qc.2.1
          (generalMonicPolynomial 4 qc.2.2)
          (restartFourPhasePartnerPolynomial d qc.1 qc.2.1
            (generalMonicPolynomial 4 qc.2.2))) ∘ insert) c
    exact hcoeff.q0.comp hinsert
  have hC : AnalyticAt ℝ
      (fun x ↦ restartFourPhaseExplicitC d q x.1
        (generalMonicPolynomial 4 x.2)
        (restartFourPhasePartnerPolynomial d q x.1
          (generalMonicPolynomial 4 x.2))) c := by
    change AnalyticAt ℝ (restartFourPhaseExplicitFactorC d ∘ insert) c
    exact hfactor.factorC.comp hinsert
  have hU : AnalyticAt ℝ
      (fun x ↦ restartFourPhaseExplicitU d q x.1
        (generalMonicPolynomial 4 x.2)
        (restartFourPhasePartnerPolynomial d q x.1
          (generalMonicPolynomial 4 x.2))) c := by
    unfold restartFourPhaseExplicitU
    exact hq0.add (ha.mul (hq1.add (ha.mul (hq2.add ha))))
  have hH0 : AnalyticAt ℝ
      (fun x ↦ (restartFourPhaseExplicitH d q x.1
        (generalMonicPolynomial 4 x.2)
        (restartFourPhasePartnerPolynomial d q x.1
          (generalMonicPolynomial 4 x.2))).coeff 0) c := by
    simp only [restartFourPhaseExplicitH]
    simp
    exact hq1.add (ha.mul (hq2.add ha))
  have hH1 : AnalyticAt ℝ
      (fun x ↦ (restartFourPhaseExplicitH d q x.1
        (generalMonicPolynomial 4 x.2)
        (restartFourPhasePartnerPolynomial d q x.1
          (generalMonicPolynomial 4 x.2))).coeff 1) c := by
    simp only [restartFourPhaseExplicitH]
    simp
    exact hq2.add ha
  apply ha.prod
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourPhaseCoordinateMap,
      restartFourPhaseExplicitCoordinates,
      restartFourPhaseCoefficientPartner] using hU
  · simpa [restartFourPhaseCoordinateMap,
      restartFourPhaseExplicitCoordinates,
      restartFourPhaseCoefficientPartner] using hC
  · simpa [restartFourPhaseCoordinateMap,
      restartFourPhaseExplicitCoordinates,
      restartFourPhaseCoefficientPartner] using hH0
  · simpa [restartFourPhaseCoordinateMap,
      restartFourPhaseExplicitCoordinates,
      restartFourPhaseCoefficientPartner] using hH1

/-- Near any regular phase state, the factor coordinates reconstruct the
incoming-times-partner product. -/
theorem eventually_restartFourPhaseCoordinateReconstruction_coordinateMap_of_stepRegular
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hstep : RestartFourPhaseStepRegular d q c) :
    ∀ᶠ x in nhds c,
      restartFourPhaseCoordinateReconstruction d q
          (restartFourPhaseCoordinateMap d q x) =
        restartFourPhaseFactorProduct x.1
          (generalMonicPolynomial 4 x.2)
          (restartFourPhaseCoefficientPartner d q x) := by
  let p : RestartFourParameterCoefficientState := (q, c)
  let insert : RestartFourPhaseCoefficientState →
      RestartFourParameterCoefficientState := fun x ↦ (q, x)
  have hinsert : AnalyticAt ℝ insert c := analyticAt_const.prod analyticAt_id
  have hrootJoint (i : Fin 6) : AnalyticAt ℝ
      (fun qc : RestartFourParameterCoefficientState ↦
        restartFourCoreRoot d qc.1 i) p := by
    change AnalyticAt ℝ
      ((fun q' : ℝ ↦ restartFourCoreRoot d q' i) ∘
        fun qc : RestartFourParameterCoefficientState ↦ qc.1) p
    exact (hroot i).comp analyticAt_fst
  have hraw := restartFourPhaseRawAnalyticData_of_regular hrootJoint hstep
  have hpartner := restartFourPhasePartnerAnalyticData_of_regular
    hrootJoint hstep hraw
  have eincoming : ∀ᶠ x in nhds c, ∀ i : Fin 6,
      (generalMonicPolynomial 4 x.2).eval
        (restartFourCoreRoot d q i) ≠ 0 := by
    rw [eventually_all]
    intro i
    have ha := (hraw.incomingEval i).comp hinsert
    exact ha.continuousAt.eventually_ne (hstep.incoming_eval_ne i)
  have epartner : ∀ᶠ x in nhds c,
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhasePartnerRawWeight d q x.1
          (generalMonicPolynomial 4 x.2))).det ≠ 0 := by
    have ha := hpartner.rawDet.comp hinsert
    exact ha.continuousAt.eventually_ne hstep.partner_raw_det_ne
  filter_upwards [eincoming, epartner] with x hx hdet
  let A := generalMonicPolynomial 4 x.2
  let B := restartFourPhaseCoefficientPartner d q x
  have hmom := restartFourPhasePartner_factor_moments
    (d := d) (q := q) (a := x.1) (A := A)
    (by simpa only [A] using hx)
    (by simpa only [A, B, restartFourPhaseCoefficientPartner] using hdet)
  have hrem := restartFourPhaseFactorRemainder_natDegree_le_one hcore hmom
  simpa only [restartFourPhaseCoordinateMap, A, B,
    restartFourPhaseCoefficientPartner] using
    (restartFourPhaseCoordinateReconstruction_explicit hrem
      (generalMonicPolynomial_isMonicOfDegree (by norm_num) x.2)
      (restartFourPhasePartnerPolynomial_isMonicOfDegree
        d q x.1 A))

/-- A pure intrinsic-normal tangent at an arbitrary regular phase satisfies
the differentiated factor identity. This is the base-independent content
of needed for the mixed-column proof. -/
theorem restartFourPhaseCoordinateMap_fderiv_pureNormal_factorIdentity_general
    {d : RestartFourAlgebraicData} {q u : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hstep : RestartFourPhaseStepRegular d q c)
    {v : RestartFourPhaseCoefficientState}
    (hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q) c) v =
      (0, ![u, 0, 0, 0])) :
    v.1 = 0 ∧ ∀ t : ℝ,
      (t - c.1) *
          ((restartFourLowerVariationPolynomial v.2).eval t *
              (restartFourPhaseCoefficientPartner d q c).eval t +
            (generalMonicPolynomial 4 c.2).eval t *
              (restartFourLowerVariationPolynomial
                ((fderiv ℝ
                  (restartFourPhasePartnerLowerCoefficients d q) c) v)
                ).eval t) =
        (restartFourDelta d q).eval t * u -
          (restartFourDelta d q).eval c.1 * u := by
  let phi := restartFourPhaseCoordinateMap d q
  let target : RestartFourPhaseCoefficientState := (0, ![u, 0, 0, 0])
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c + s • v
  let bcoeff := restartFourPhasePartnerLowerCoefficients d q
  let db : Fin 4 → ℝ := (fderiv ℝ bcoeff c) v
  let pJet := restartFourLowerVariationPolynomial v.2
  let qJet := restartFourLowerVariationPolynomial db
  have hline0 : line 0 = c := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c
  have hphi : AnalyticAt ℝ phi c := by
    simpa only [phi] using
      restartFourPhaseCoordinateMap_analyticAt_of_stepRegular hroot hcore hstep
  have hphiLineRaw : HasDerivAt (fun s ↦ phi (line s))
      ((fderiv ℝ phi c) v) 0 :=
    hphi.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
  have hphiLine : HasDerivAt (fun s ↦ phi (line s)) target 0 := by
    simpa only [phi, target] using hv ▸ hphiLineRaw
  have houtputRoot :=
    (hasFDerivAt_fst (p := phi (line 0))).comp_hasDerivAt 0 hphiLine
  have hrootFun :
      (Prod.fst ∘ fun s ↦ phi (line s)) = Prod.fst ∘ line := by
    funext s
    rfl
  rw [hrootFun] at houtputRoot
  have hinputRoot :=
    (hasFDerivAt_fst (p := line 0)).comp_hasDerivAt 0 hline
  have hva : v.1 = 0 := by
    have ht := hinputRoot.unique houtputRoot
    simpa [target] using ht
  refine ⟨hva, ?_⟩
  intro t
  have hrootLine (s : ℝ) : (line s).1 = c.1 := by
    simp [line, hva]
  have hcoeffLine : HasDerivAt (fun s ↦ (line s).2) v.2 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).mul_const (v.2 j)).const_add
        (c.2 j)
  have hbAnalytic : AnalyticAt ℝ bcoeff c := by
    simpa only [bcoeff] using
      restartFourPhasePartnerLowerCoefficients_analyticAt_of_stepRegular
        hroot hstep
  have hbLineRaw :=
    hbAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
  have hbLine : HasDerivAt (fun s ↦ bcoeff (line s)) db 0 := by
    change HasDerivAt (bcoeff ∘ line) db 0
    simpa only [db] using hbLineRaw
  have hA0 : generalMonicPolynomial 4 (line 0).2 =
      generalMonicPolynomial 4 c.2 := by rw [hline0]
  have hB0 : generalMonicPolynomial 4 (bcoeff (line 0)) =
      restartFourPhaseCoefficientPartner d q c := by
    rw [hline0]
    exact (restartFourPhaseCoefficientPartner_eq_generalMonicPolynomial
      d q c).symm
  have hlocal :=
    eventually_restartFourPhaseCoordinateReconstruction_coordinateMap_of_stepRegular
      hroot hcore hstep
  have hlocalLine : ∀ᶠ s in nhds (0 : ℝ),
      restartFourPhaseCoordinateReconstruction d q (phi (line s)) =
        restartFourPhaseFactorProduct (line s).1
          (generalMonicPolynomial 4 (line s).2)
          (restartFourPhaseCoefficientPartner d q (line s)) := by
    have ht : Tendsto line (nhds 0) (nhds c) := by
      simpa only [hline0] using hline.continuousAt.tendsto
    simpa only [phi] using ht.eventually hlocal
  let recEval : RestartFourPhaseCoefficientState → ℝ := fun y ↦
    (restartFourPhaseCoordinateReconstruction d q y).eval t
  have hrecDiff : DifferentiableAt ℝ recEval (phi c) :=
    (restartFourPhaseCoordinateReconstruction_eval_analyticAt
      d q t (phi c)).differentiableAt
  have hrecActualRaw : HasDerivAt
      (recEval ∘ fun s ↦ phi (line s))
      ((fderiv ℝ recEval (phi c)) target) 0 :=
    hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hphiLine (by rw [hline0])
  let targetLine : ℝ → RestartFourPhaseCoefficientState :=
    fun s ↦ phi c + s • target
  have htargetLine : HasDerivAt targetLine target 0 := by
    simpa [targetLine] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const target).const_add (phi c)
  have htargetZero : targetLine 0 = phi c := by simp [targetLine]
  have hrecTargetRaw : HasDerivAt (recEval ∘ targetLine)
      ((fderiv ℝ recEval (phi c)) target) 0 :=
    hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 htargetLine htargetZero.symm
  let slope := (restartFourDelta d q).eval t * u -
    (restartFourDelta d q).eval c.1 * u
  have hphiFst : (phi c).1 = c.1 := rfl
  have htargetFun : (recEval ∘ targetLine) =
      fun s ↦ recEval (phi c) + s * slope := by
    funext s
    simp [recEval, targetLine, slope, target,
      restartFourPhaseCoordinateReconstruction]
    rw [hphiFst]
    ring
  have hrecTargetExplicit : HasDerivAt (recEval ∘ targetLine) slope 0 := by
    rw [htargetFun]
    simpa using (hasDerivAt_id (x := (0 : ℝ))).mul_const slope
      |>.const_add (recEval (phi c))
  have hrecActual : HasDerivAt
      (recEval ∘ fun s ↦ phi (line s)) slope 0 :=
    hrecActualRaw.congr_deriv (hrecTargetRaw.unique hrecTargetExplicit)
  have hfactorActual : HasDerivAt
      (fun s ↦
        (restartFourPhaseFactorProduct (line s).1
          (generalMonicPolynomial 4 (line s).2)
          (restartFourPhaseCoefficientPartner d q (line s))).eval t)
      slope 0 := by
    apply hrecActual.congr_of_eventuallyEq
    filter_upwards [hlocalLine] with s hs
    exact (congrArg (fun P : ℝ[X] ↦ P.eval t) hs).symm
  have hAi := HasDerivAt.generalMonicPolynomial_four_eval hcoeffLine t
  have hBi := HasDerivAt.generalMonicPolynomial_four_eval hbLine t
  have hAB := hAi.mul hBi
  rw [hA0, hB0] at hAB
  have hroot : HasDerivAt (fun _ : ℝ ↦ t - c.1) 0 0 :=
    hasDerivAt_const 0 _
  have hdirect := hroot.mul hAB
  have hdirect' : HasDerivAt
      (fun s ↦
        (restartFourPhaseFactorProduct (line s).1
          (generalMonicPolynomial 4 (line s).2)
          (restartFourPhaseCoefficientPartner d q (line s))).eval t)
      ((t - c.1) *
        (pJet.eval t *
            (restartFourPhaseCoefficientPartner d q c).eval t +
          (generalMonicPolynomial 4 c.2).eval t * qJet.eval t)) 0 := by
    rw [show (fun s ↦
        (restartFourPhaseFactorProduct (line s).1
          (generalMonicPolynomial 4 (line s).2)
          (restartFourPhaseCoefficientPartner d q (line s))).eval t) =
      (fun _ : ℝ ↦ t - c.1) *
        ((fun s ↦ (generalMonicPolynomial 4 (line s).2).eval t) *
          fun s ↦ (generalMonicPolynomial 4 (bcoeff (line s))).eval t) by
      funext s
      simp only [restartFourPhaseFactorProduct, eval_mul, eval_sub, eval_X,
        eval_C, restartFourPhaseCoefficientPartner_eq_generalMonicPolynomial,
        hrootLine, bcoeff]
      simp only [Pi.mul_apply]
      ring]
    simpa only [zero_mul, zero_add, pJet, qJet, db] using hdirect
  have hu := hdirect'.unique hfactorActual
  simpa only [pJet, qJet, db, slope] using hu

end

end ProofProject
