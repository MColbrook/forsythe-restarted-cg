module

public import ProofProject.RestartFourPhasePureNormalDifferential
public import ProofProject.RestartFourFactorCoordinateLinear

@[expose] public section


/-!
# The complete first differential of the restart-four phase chart

The exact reconstruction identity identifies all four non-root components
of the phase-coordinate differential with quotient/remainder extraction from
the incoming and partner quartic jets.  The recovery-root derivative cancels
against the derivative of the factor `X-a`; hence no assertion about that
derivative is required.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 5000000

/-- Every tangent to the actual coefficient chart satisfies the linearized
factor identity whose four coefficients are its phase-coordinate tangent. -/
theorem restartFourPhaseCoordinateMap_fderiv_factorIdentity
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0)
    (v : RestartFourPhaseCoefficientState) :
    let c₀ := restartFourPhaseCoefficientBase a
    let bcoeff := restartFourPhasePartnerLowerCoefficients d q
    let db := (fderiv ℝ bcoeff c₀) v
    let pJet := restartFourLowerVariationPolynomial v.2
    let qJet := restartFourLowerVariationPolynomial db
    let out := (fderiv ℝ (restartFourPhaseCoordinateMap d q) c₀) v
    pJet * restartFourQ q + restartFourP * qJet =
      C (out.2 1) + C (out.2 0) * restartFourLPolynomial d q a +
        restartFourDelta d q * (C (out.2 2) + C (out.2 3) * X) := by
  dsimp only
  let c₀ := restartFourPhaseCoefficientBase a
  let phi := restartFourPhaseCoordinateMap d q
  let bcoeff := restartFourPhasePartnerLowerCoefficients d q
  let db : Fin 4 → ℝ := (fderiv ℝ bcoeff c₀) v
  let pJet := restartFourLowerVariationPolynomial v.2
  let qJet := restartFourLowerVariationPolynomial db
  let out : RestartFourPhaseCoefficientState := (fderiv ℝ phi c₀) v
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  have hline₀ : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hphiAnalytic : AnalyticAt ℝ phi c₀ := by
    simpa [phi, c₀] using
      (restartFourPhaseCoordinateMap_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hphiLine : HasDerivAt (fun s ↦ phi (line s)) out 0 := by
    exact hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline₀.symm
  have houtputRoot :=
    (hasFDerivAt_fst (p := phi (line 0))).comp_hasDerivAt 0 hphiLine
  have hrootFun :
      (Prod.fst ∘ fun s ↦ phi (line s)) = Prod.fst ∘ line := by
    funext s
    rfl
  rw [hrootFun] at houtputRoot
  have hinputRoot :=
    (hasFDerivAt_fst (p := line 0)).comp_hasDerivAt 0 hline
  have houtRoot : out.1 = v.1 := houtputRoot.unique hinputRoot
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
  have hphiBase : phi c₀ =
      (a, ![0, restartFourC, (restartFourH d q).coeff 0,
        (restartFourH d q).coeff 1]) := by
    simpa [phi, c₀] using
      (restartFourPhaseCoordinateMap_base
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
  have hfixedProduct :
      restartFourP * restartFourQ q =
        C restartFourC + restartFourDelta d q * restartFourH d q := by
    rw [restartFourFminus] at hfactor
    linear_combination hfactor
  have hjetEval (t : ℝ) :
      (t - a) *
          (pJet.eval t * (restartFourQ q).eval t +
            restartFourP.eval t * qJet.eval t) =
        (restartFourDelta d q).eval t *
            ((t - a) * (out.2 3 * t + out.2 2) + out.2 0) +
          out.2 1 * t -
          ((restartFourDelta d q).eval a * out.2 0 +
            a * out.2 1) := by
    let recEval : RestartFourPhaseCoefficientState → ℝ := fun y ↦
      (restartFourPhaseCoordinateReconstruction d q y).eval t
    have hrecDiff : DifferentiableAt ℝ recEval (phi c₀) :=
      (restartFourPhaseCoordinateReconstruction_eval_analyticAt
        d q t (phi c₀)).differentiableAt
    have hrecActualRaw : HasDerivAt
        (recEval ∘ fun s ↦ phi (line s))
        ((fderiv ℝ recEval (phi c₀)) out) 0 := by
      exact hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hphiLine (by rw [hline₀])
    let targetLine : ℝ → RestartFourPhaseCoefficientState :=
      fun s ↦ phi c₀ + s • out
    have htargetLine : HasDerivAt targetLine out 0 := by
      simpa [targetLine] using
        ((hasDerivAt_id (x := (0 : ℝ))).smul_const out).const_add
          (phi c₀)
    have hrecTargetRaw : HasDerivAt (recEval ∘ targetLine)
        ((fderiv ℝ recEval (phi c₀)) out) 0 := by
      exact hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
        0 htargetLine (by simp [targetLine])
    let recJet : ℝ :=
      -(out.1) *
          ((restartFourP * restartFourQ q).eval t) +
        (restartFourDelta d q).eval t *
            ((t - a) * (out.2 3 * t + out.2 2) + out.2 0) +
          out.2 1 * t -
          ((restartFourDelta d q).eval a * out.2 0 +
            a * out.2 1)
    have htarget₀ : targetLine 0 = phi c₀ := by simp [targetLine]
    have ha : HasDerivAt (fun s ↦ (targetLine s).1) out.1 0 := by
      have ht :=
        (hasFDerivAt_fst (p := targetLine 0)).comp_hasDerivAt 0 htargetLine
      change HasDerivAt (fun s ↦ (targetLine s).1) out.1 0 at ht
      exact ht
    have hc (j : Fin 4) :
        HasDerivAt (fun s ↦ (targetLine s).2 j) (out.2 j) 0 := by
      have hsnd :=
        (hasFDerivAt_snd (p := targetLine 0)).comp_hasDerivAt 0 htargetLine
      exact hasDerivAt_pi.1 hsnd j
    let deltaSlope : ℝ :=
      deriv (fun x ↦ (restartFourDelta d q).eval x) a * out.1
    have hdeltaA : HasDerivAt
        (fun s ↦ (restartFourDelta d q).eval (targetLine s).1)
        deltaSlope 0 := by
      have hpoly : HasDerivAt
          (fun x ↦ (restartFourDelta d q).eval x)
          (deriv (fun x ↦ (restartFourDelta d q).eval x) a) a :=
        (AnalyticOnNhd.eval_polynomial (restartFourDelta d q) a
          (Set.mem_univ a)).differentiableAt.hasDerivAt
      exact hpoly.comp_of_eq 0 ha (by rw [htarget₀, hphiBase])
    have hquadratic : HasDerivAt
        (fun s ↦ t ^ 2 + (targetLine s).2 3 * t +
          (targetLine s).2 2)
        (out.2 3 * t + out.2 2) 0 := by
      have ht := (((hc 3).mul_const t).const_add (t ^ 2)).add (hc 2)
      change HasDerivAt
        (fun s ↦ t ^ 2 + (targetLine s).2 3 * t +
          (targetLine s).2 2) _ 0 at ht
      simpa only using ht
    have hrootFactor : HasDerivAt
        (fun s ↦ t - (targetLine s).1) (-out.1) 0 := by
      have ht := (hasDerivAt_const (x := (0 : ℝ)) t).sub ha
      change HasDerivAt (fun s ↦ t - (targetLine s).1) _ 0 at ht
      simpa only [zero_sub] using ht
    have hinner := (hrootFactor.mul hquadratic).add (hc 0)
    have hmain := hinner.const_mul ((restartFourDelta d q).eval t)
    have hlinear := (hc 1).mul_const t
    have hlast := (hdeltaA.mul (hc 0)).neg.sub (ha.mul (hc 1))
    have hsum := (hmain.add hlinear).add hlast
    have hrecTargetCalc : HasDerivAt (recEval ∘ targetLine)
        ((restartFourDelta d q).eval t *
              ((-out.1) *
                  (t ^ 2 + (restartFourH d q).coeff 1 * t +
                    (restartFourH d q).coeff 0) +
                (t - a) * (out.2 3 * t + out.2 2) + out.2 0) +
          out.2 1 * t -
          ((restartFourDelta d q).eval a * out.2 0 +
            out.1 * restartFourC + a * out.2 1)) 0 := by
      apply (hsum.congr_of_eventuallyEq (f₁ := recEval ∘ targetLine) ?_).congr_deriv
      · rw [htarget₀, hphiBase]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_succ,
          Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
          Matrix.vecTail, Function.comp_apply, zero_mul, add_zero,
          deltaSlope, zero_add, neg_zero]
        ring
      · filter_upwards with s
        simp only [recEval, Function.comp_apply,
          restartFourPhaseCoordinateReconstruction,
          eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_pow,
          Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply]
        ring
    have hrecTarget : HasDerivAt (recEval ∘ targetLine) recJet 0 := by
      apply hrecTargetCalc.congr_deriv
      dsimp only [recJet]
      have hevalFixed := congrArg (fun P : ℝ[X] ↦ P.eval t) hfixedProduct
      simp only [eval_add, eval_mul, eval_C] at hevalFixed
      have hHeval : (restartFourH d q).eval t =
          t ^ 2 + (restartFourH d q).coeff 1 * t +
            (restartFourH d q).coeff 0 := by
        have hHmonic : IsMonicOfDegree (restartFourH d q) 2 := by
          simpa only [restartFourH] using
            (isMonicOfDegree_finprod_X_sub_C 2
              (restartFourRemovedRoot d q))
        have ht := eval_eq_generalMonicEval_of_isMonicOfDegree
          (by norm_num) hHmonic t
        calc
          (restartFourH d q).eval t =
              t ^ 2 + ((restartFourH d q).coeff 0 +
                (restartFourH d q).coeff 1 * t) := by
            simpa [generalMonicEval, lowerPolynomialEval,
              Fin.sum_univ_succ] using ht
          _ = t ^ 2 + (restartFourH d q).coeff 1 * t +
              (restartFourH d q).coeff 0 := by ring
      have hprodEval : (restartFourP * restartFourQ q).eval t =
          restartFourC + (restartFourDelta d q).eval t *
            (restartFourH d q).eval t := by
        simpa only [eval_mul] using hevalFixed
      rw [hprodEval, hHeval]
      ring
    have hrecActual : HasDerivAt
        (recEval ∘ fun s ↦ phi (line s)) recJet 0 :=
      hrecActualRaw.congr_deriv (hrecTargetRaw.unique hrecTarget)
    have hfactorActual := hrecActual.congr_of_eventuallyEq (by
      filter_upwards [hlocalLine] with s hs
      exact (congrArg (fun R : ℝ[X] ↦ R.eval t) hs).symm)
    have hrootLine : HasDerivAt (fun s ↦ t - (line s).1) (-v.1) 0 := by
      rw [show (fun s ↦ t - (line s).1) =
          fun s ↦ (t - a) + s * (-v.1) by
        funext s
        simp [line, c₀, restartFourPhaseCoefficientBase]
        ring]
      simpa using
        ((hasDerivAt_id' (0 : ℝ)).mul_const (-v.1)).const_add (t - a)
    have hAeval := HasDerivAt.generalMonicPolynomial_four_eval hcoeffLine t
    have hBeval := HasDerivAt.generalMonicPolynomial_four_eval hbLine t
    have hAB := hAeval.mul hBeval
    rw [hA₀, hB₀] at hAB
    have hAB' : HasDerivAt
        (fun s ↦
          (generalMonicPolynomial 4 (line s).2).eval t *
            (generalMonicPolynomial 4 (bcoeff (line s))).eval t)
        (pJet.eval t * (restartFourQ q).eval t +
          restartFourP.eval t * qJet.eval t) 0 := by
      change HasDerivAt
        (fun s ↦
          (generalMonicPolynomial 4 (line s).2).eval t *
            (generalMonicPolynomial 4 (bcoeff (line s))).eval t) _ 0 at hAB
      simpa only [pJet, qJet, db] using hAB
    have hdirect := hrootLine.mul hAB'
    have hdirect' : HasDerivAt
        (fun s ↦
          (restartFourPhaseFactorProduct (line s).1
            (generalMonicPolynomial 4 (line s).2)
            (restartFourPhaseCoefficientPartner d q (line s))).eval t)
        ((-v.1) * (restartFourP.eval t * (restartFourQ q).eval t) +
          (t - a) *
            (pJet.eval t * (restartFourQ q).eval t +
              restartFourP.eval t * qJet.eval t)) 0 := by
      let directFun : ℝ → ℝ := fun s ↦
        (t - (line s).1) *
          ((generalMonicPolynomial 4 (line s).2).eval t *
            (generalMonicPolynomial 4 (bcoeff (line s))).eval t)
      have hfun : (fun s ↦
          (restartFourPhaseFactorProduct (line s).1
            (generalMonicPolynomial 4 (line s).2)
            (restartFourPhaseCoefficientPartner d q (line s))).eval t) =
          directFun := by
        funext s
        simp only [directFun, restartFourPhaseFactorProduct, eval_mul,
          eval_sub, eval_X, eval_C,
          restartFourPhaseCoefficientPartner_eq_generalMonicPolynomial,
          bcoeff]
        ring
      rw [hfun]
      apply hdirect.congr_deriv
      rw [hline₀] at hA₀ hB₀ ⊢
      rw [hA₀, hB₀]
      simp [c₀, restartFourPhaseCoefficientBase]
    have heq := hdirect'.unique hfactorActual
    dsimp only [recJet] at heq
    rw [houtRoot] at heq
    rw [show restartFourP.eval t * (restartFourQ q).eval t =
        (restartFourP * restartFourQ q).eval t by simp] at heq
    linarith
  have hscaledIdentity :
      (X - C a) *
          (pJet * restartFourQ q + restartFourP * qJet) =
        (X - C a) *
          (C (out.2 1) + C (out.2 0) * restartFourLPolynomial d q a +
            restartFourDelta d q * (C (out.2 2) + C (out.2 3) * X)) := by
    apply Polynomial.funext
    intro t
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add]
    rw [hjetEval t]
    have hL := congrArg (fun P : ℝ[X] ↦ P.eval t)
      (restartFourLPolynomial_identity d q a)
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hL
    calc
      (restartFourDelta d q).eval t *
              ((t - a) * (out.2 3 * t + out.2 2) + out.2 0) +
            out.2 1 * t -
            ((restartFourDelta d q).eval a * out.2 0 + a * out.2 1) =
          (t - a) *
              (out.2 1 + (restartFourDelta d q).eval t *
                (out.2 2 + out.2 3 * t)) +
            out.2 0 *
              ((restartFourDelta d q).eval t -
                (restartFourDelta d q).eval a) := by ring
      _ = (t - a) *
          (out.2 1 + out.2 0 *
              (restartFourLPolynomial d q a).eval t +
            (restartFourDelta d q).eval t *
              (out.2 2 + out.2 3 * t)) := by rw [← hL]; ring
  exact mul_left_cancel₀ (monic_X_sub_C a).ne_zero hscaledIdentity

/-- Thus the non-root phase-coordinate derivative is exactly the linear
quotient/remainder decoder applied to the two monic-quartic jets. -/
theorem restartFourPhaseCoordinateMap_fderiv_factorCoordinates
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0)
    (v : RestartFourPhaseCoefficientState) :
    let c₀ := restartFourPhaseCoefficientBase a
    let db := (fderiv ℝ
      (restartFourPhasePartnerLowerCoefficients d q) c₀) v
    let pJet := restartFourLowerVariationPolynomial v.2
    let qJet := restartFourLowerVariationPolynomial db
    let out := (fderiv ℝ (restartFourPhaseCoordinateMap d q) c₀) v
    out.2 = ![restartFourFactorJetNormal d q a pJet qJet,
      restartFourFactorJetTangent d q a pJet qJet 0,
      restartFourFactorJetTangent d q a pJet qJet 1,
      restartFourFactorJetTangent d q a pJet qJet 2] := by
  dsimp only
  let c₀ := restartFourPhaseCoefficientBase a
  let db := (fderiv ℝ
    (restartFourPhasePartnerLowerCoefficients d q) c₀) v
  let pJet := restartFourLowerVariationPolynomial v.2
  let qJet := restartFourLowerVariationPolynomial db
  let out := (fderiv ℝ (restartFourPhaseCoordinateMap d q) c₀) v
  have hid := restartFourPhaseCoordinateMap_fderiv_factorIdentity
    hfactor hcore hdetQ v
  have hqr := restartFourFactorJet_div_mod_of_factorIdentity
    d q a (out.2 0) (out.2 1) (out.2 2) (out.2 3) pJet qJet
    (by simpa only [c₀, db, pJet, qJet, out] using hid)
  have hnormal : restartFourFactorJetNormal d q a pJet qJet = out.2 0 := by
    rw [restartFourFactorJetNormal, hqr.1]
    simp
  have hH : restartFourFactorJetH d q a pJet qJet =
      C (out.2 2) + C (out.2 3) * X := by
    rw [restartFourFactorJetH, hqr.1, hnormal]
    rw [show C (out.2 0) +
          (X - C a) * (C (out.2 2) + C (out.2 3) * X) -
          C (out.2 0) =
        (X - C a) * (C (out.2 2) + C (out.2 3) * X) by ring]
    exact Polynomial.mul_divByMonic_cancel_left _ (monic_X_sub_C a)
  funext j
  change out.2 j = _
  fin_cases j
  · exact hnormal.symm
  · rw [restartFourFactorJetTangent]
    simp only [Matrix.cons_val_zero]
    rw [hqr.2]
    simp
  · rw [restartFourFactorJetTangent]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hH]
    simp
  · rw [restartFourFactorJetTangent]
    simp only [Matrix.cons_val_two, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [hH]
    simp

end

end ProofProject
