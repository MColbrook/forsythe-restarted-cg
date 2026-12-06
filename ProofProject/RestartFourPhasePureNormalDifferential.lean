module

public import ProofProject.RestartFourPhaseCoordinateJacobian
public import ProofProject.RestartFourPureNormalPhase

@[expose] public section


/-!
# The pure-normal phase differential

This file connects the abstract quotient and coprime split in
`RestartFourPureNormalPhase` to the derivative of the actual canonical
phase-coordinate map. It is the differential form of the first identity
in the two-restart expansion.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 3000000

/-- If an actual coefficient tangent has only intrinsic `U`-component `u`,
then the incoming and canonical-partner polynomial tangents are exactly the
unique coprime split of the quotient in the two-restart expansion. -/
theorem restartFourPhaseCoordinateMap_fderiv_pureNormal_split
    {d : RestartFourAlgebraicData} {q a u : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0)
    {v : RestartFourPhaseCoefficientState}
    (hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a)) v =
        (0, ![u, 0, 0, 0])) :
    v.1 = 0 ∧
      restartFourQ q * restartFourLowerVariationPolynomial v.2 +
          restartFourP * restartFourLowerVariationPolynomial
            ((fderiv ℝ
              (restartFourPhasePartnerLowerCoefficients d q)
              (restartFourPhaseCoefficientBase a)) v) =
        restartFourPureNormalQuotient d q a u := by
  let c₀ := restartFourPhaseCoefficientBase a
  let phi := restartFourPhaseCoordinateMap d q
  let target : RestartFourPhaseCoefficientState := (0, ![u, 0, 0, 0])
  let line : ℝ → RestartFourPhaseCoefficientState :=
    fun s ↦ c₀ + s • v
  let bcoeff := restartFourPhasePartnerLowerCoefficients d q
  let db : Fin 4 → ℝ := (fderiv ℝ bcoeff c₀) v
  let pJet := restartFourLowerVariationPolynomial v.2
  let qJet := restartFourLowerVariationPolynomial db
  have hline₀ : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hphiAnalytic : AnalyticAt ℝ phi c₀ := by
    simpa [phi, c₀] using
      (restartFourPhaseCoordinateMap_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hphiLineRaw : HasDerivAt (fun s ↦ phi (line s))
      ((fderiv ℝ phi c₀) v) 0 := by
    exact hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline₀.symm
  have hphiLine : HasDerivAt (fun s ↦ phi (line s)) target 0 := by
    simpa [phi, c₀, target] using (hv ▸ hphiLineRaw)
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
  have hrootLine (s : ℝ) : (line s).1 = a := by
    simp [line, c₀, restartFourPhaseCoefficientBase, hva]
  have hcoeffLine : HasDerivAt (fun s ↦ (line s).2) v.2 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).mul_const (v.2 j)).const_add
        (c₀.2 j)
  have hbAnalytic : AnalyticAt ℝ bcoeff c₀ := by
    simpa [bcoeff, c₀] using
      (restartFourPhasePartnerLowerCoefficients_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hbLineRaw :=
    hbAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline₀.symm
  have hbLine : HasDerivAt (fun s ↦ bcoeff (line s)) db 0 := by
    change HasDerivAt (bcoeff ∘ line) db 0
    simpa only [db] using hbLineRaw
  have hA₀ : generalMonicPolynomial 4 (line 0).2 = restartFourP := by
    rw [hline₀]
    simp [c₀]
  have hB₀ : generalMonicPolynomial 4 (bcoeff (line 0)) =
      restartFourQ q := by
    rw [hline₀]
    rw [← restartFourPhaseCoefficientPartner_eq_generalMonicPolynomial]
    simpa [c₀] using
      (restartFourPhaseCoefficientPartner_base_eq_Q
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hlocal :=
    eventually_restartFourPhaseCoordinateReconstruction_coordinateMap
      (d := d) (q := q) (a := a) hfactor hcore hdetQ
  have hlocalLine : ∀ᶠ s in nhds (0 : ℝ),
      restartFourPhaseCoordinateReconstruction d q (phi (line s)) =
        restartFourPhaseFactorProduct (line s).1
          (generalMonicPolynomial 4 (line s).2)
          (restartFourPhaseCoefficientPartner d q (line s)) := by
    have hlineT : Tendsto line (nhds (0 : ℝ)) (nhds c₀) := by
      simpa [hline₀] using hline.continuousAt.tendsto
    simpa [phi, c₀] using hlineT.eventually hlocal
  have hphiBase : phi c₀ =
      (a, ![0, restartFourC, (restartFourH d q).coeff 0,
        (restartFourH d q).coeff 1]) := by
    simpa [phi, c₀] using
      (restartFourPhaseCoordinateMap_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hjetEval (t : ℝ) :
      (t - a) *
          ((pJet.eval t) * (restartFourQ q).eval t +
            restartFourP.eval t * qJet.eval t) =
        (restartFourDelta d q).eval t * u -
          restartFourPureNormalRemainder d q a u := by
    let recEval : RestartFourPhaseCoefficientState → ℝ :=
      fun y ↦ (restartFourPhaseCoordinateReconstruction d q y).eval t
    have hrecDiff : DifferentiableAt ℝ recEval (phi c₀) :=
      (restartFourPhaseCoordinateReconstruction_eval_analyticAt
        d q t (phi c₀)).differentiableAt
    have hrecRaw : HasDerivAt
        (recEval ∘ fun s ↦ phi (line s))
        ((fderiv ℝ recEval (phi c₀)) target) 0 := by
      exact hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hphiLine (by rw [hline₀])
    let targetLine : ℝ → RestartFourPhaseCoefficientState :=
      fun s ↦ phi c₀ + s • target
    have htargetLine : HasDerivAt targetLine target 0 := by
      simpa [targetLine] using
        ((hasDerivAt_id (x := (0 : ℝ))).smul_const target).const_add
          (phi c₀)
    have htargetRaw : HasDerivAt (recEval ∘ targetLine)
        ((fderiv ℝ recEval (phi c₀)) target) 0 := by
      exact hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
        0 htargetLine (by simp [targetLine])
    have htargetFormula : (recEval ∘ targetLine) =
        fun s ↦ recEval (phi c₀) +
          s * ((restartFourDelta d q).eval t * u -
            restartFourPureNormalRemainder d q a u) := by
      funext s
      change recEval (targetLine s) = _
      rw [show targetLine s =
          (a, ![s * u, restartFourC,
            (restartFourH d q).coeff 0,
            (restartFourH d q).coeff 1]) by
        dsimp only [targetLine]
        rw [hphiBase]
        apply Prod.ext
        · simp [target]
        · funext j
          fin_cases j <;> simp [target]]
      rw [hphiBase]
      simp only [Function.comp_apply, recEval,
        restartFourPhaseCoordinateReconstruction, eval_add, eval_mul,
        eval_sub, eval_X, eval_C, eval_pow]
      simp [restartFourPureNormalRemainder]
      ring
    have htargetExplicit : HasDerivAt (recEval ∘ targetLine)
        ((restartFourDelta d q).eval t * u -
          restartFourPureNormalRemainder d q a u) 0 := by
      rw [htargetFormula]
      simpa using
        ((hasDerivAt_id' (0 : ℝ)).mul_const
          ((restartFourDelta d q).eval t * u -
            restartFourPureNormalRemainder d q a u)).const_add
          (recEval (phi c₀))
    have hrec : HasDerivAt (recEval ∘ fun s ↦ phi (line s))
        ((restartFourDelta d q).eval t * u -
          restartFourPureNormalRemainder d q a u) 0 := by
      exact hrecRaw.congr_deriv (htargetRaw.unique htargetExplicit)
    have hfactorDeriv := hrec.congr_of_eventuallyEq (by
      filter_upwards [hlocalLine] with s hs
      exact (congrArg (fun R : ℝ[X] ↦ R.eval t) hs).symm)
    have hAeval := HasDerivAt.generalMonicPolynomial_four_eval hcoeffLine t
    have hBeval := HasDerivAt.generalMonicPolynomial_four_eval hbLine t
    have hAB := hAeval.mul hBeval
    rw [hA₀, hB₀] at hAB
    have hscaled := (hasDerivAt_const (x := (0 : ℝ)) (t - a)).mul hAB
    have hdirect : HasDerivAt
        (fun s ↦
          (restartFourPhaseFactorProduct (line s).1
            (generalMonicPolynomial 4 (line s).2)
            (restartFourPhaseCoefficientPartner d q (line s))).eval t)
        ((t - a) *
          ((pJet.eval t) * (restartFourQ q).eval t +
            restartFourP.eval t * qJet.eval t)) 0 := by
      rw [show (fun s ↦
          (restartFourPhaseFactorProduct (line s).1
            (generalMonicPolynomial 4 (line s).2)
            (restartFourPhaseCoefficientPartner d q (line s))).eval t) =
          (fun _ : ℝ ↦ t - a) *
            ((fun s ↦ (generalMonicPolynomial 4 (line s).2).eval t) *
              fun s ↦
                (generalMonicPolynomial 4 (bcoeff (line s))).eval t) by
        funext s
        simp [restartFourPhaseFactorProduct, eval_mul, hrootLine,
          restartFourPhaseCoefficientPartner_eq_generalMonicPolynomial,
          bcoeff]
        ring]
      exact hscaled.congr_deriv (by simp [pJet, qJet, db])
    exact hdirect.unique hfactorDeriv
  have hproductJet :
      (X - C a) *
          (pJet * restartFourQ q + restartFourP * qJet) =
        C u * restartFourDelta d q -
          C (restartFourPureNormalRemainder d q a u) := by
    apply Polynomial.funext
    intro t
    convert hjetEval t using 1 <;>
      simp [eval_mul, eval_add, eval_sub, eval_X, eval_C] <;> ring
  have hsplit : restartFourQ q * pJet + restartFourP * qJet =
      restartFourPureNormalQuotient d q a u := by
    have hmul : (X - C a) *
        (pJet * restartFourQ q + restartFourP * qJet) =
      (X - C a) * restartFourPureNormalQuotient d q a u := by
      rw [hproductJet,
        restartFourPureNormal_division_identity d q a u]
      ring
    have hcancel := mul_left_cancel₀ (monic_X_sub_C a).ne_zero hmul
    simpa [mul_comm] using hcancel
  refine ⟨hva, ?_⟩
  simpa only [pJet, qJet, db, bcoeff, c₀] using hsplit

end

end ProofProject
