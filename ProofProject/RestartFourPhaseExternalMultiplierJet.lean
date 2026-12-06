module

public import ProofProject.RestartFourPhasePureNormalDifferential

@[expose] public section


/-!
# The external multiplier first jet in phase coordinates

On the zero-external face, the two-block multiplier at an external node is
the square of the incoming/partner polynomial product divided by the square
of the phase factor coordinate. Differentiating this one expression gives
both terms in the two-restart expansion: the pure-normal coefficient `ell_h` and the fixed-sheet
functional `D_h`. In particular, differentiating the denominator supplies
the second copy of the constant factor-coordinate variation.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 3000000

/-- The normalized two-block multiplier attached to external node `h`,
written entirely in the intrinsic coefficient/phase chart. -/
def restartFourPhaseExternalMultiplier
    (d : RestartFourAlgebraicData) (q : ℝ) (h : Fin 2)
    (c : RestartFourPhaseCoefficientState) : ℝ :=
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhaseCoefficientPartner d q c
  let factorC := (restartFourPhaseCoordinateMap d q c).2 1
  ((A.eval (restartFourExternalRoot d q h) *
      B.eval (restartFourExternalRoot d q h)) / factorC) ^ 2

/-- At a displayed fixed-sheet point the normalized external multiplier is
exactly one. -/
theorem restartFourPhaseExternalMultiplier_base
    {d : RestartFourAlgebraicData} {q a : ℝ} (h : Fin 2)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    restartFourPhaseExternalMultiplier d q h
        (restartFourPhaseCoefficientBase a) = 1 := by
  have hphi := restartFourPhaseCoordinateMap_base
    (d := d) (q := q) (a := a) hfactor hcore hdetQ
  have hpartner := restartFourPhaseCoefficientPartner_base_eq_Q
    (d := d) (q := q) (a := a) hfactor hcore hdetQ
  have hprod := restartFour_externalRoot_product_eq_neg_C hplus h
  simp only [restartFourPhaseExternalMultiplier,
    restartFourPhaseCoefficientBase_polynomial, hpartner, hphi,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [hprod]
  norm_num [restartFourC]

/-- The complete weight-one first jet of the normalized external multiplier.
The target tangent is ordered `(u, deltaC, deltaH0, deltaH1)`. -/
theorem hasDerivAt_restartFourPhaseExternalMultiplier_of_phaseJet
    {d : RestartFourAlgebraicData} {q a u deltaC deltaH0 deltaH1 : ℝ}
    {h : Fin 2}
    (hq : q ∈ restartFourQInterval)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0)
    (hxa : restartFourExternalRoot d q h ≠ a)
    {v : RestartFourPhaseCoefficientState}
    (hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a)) v =
        (0, ![u, deltaC, deltaH0, deltaH1])) :
    HasDerivAt
      (fun s : ℝ ↦ restartFourPhaseExternalMultiplier d q h
        (restartFourPhaseCoefficientBase a + s • v))
      (restartFourEll d q a h * u +
        restartFourDApply d q h ![deltaC, deltaH0, deltaH1]) 0 := by
  let c0 := restartFourPhaseCoefficientBase a
  let phi := restartFourPhaseCoordinateMap d q
  let target : RestartFourPhaseCoefficientState :=
    (0, ![u, deltaC, deltaH0, deltaH1])
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c0 + s • v
  let bcoeff := restartFourPhasePartnerLowerCoefficients d q
  let db : Fin 4 → ℝ := (fderiv ℝ bcoeff c0) v
  let x := restartFourExternalRoot d q h
  let delta := restartFourDelta d q
  let product : ℝ → ℝ := fun s ↦
    (generalMonicPolynomial 4 (line s).2).eval x *
      (generalMonicPolynomial 4 (bcoeff (line s))).eval x
  have hline0 : line 0 = c0 := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c0
  have hphiAnalytic : AnalyticAt ℝ phi c0 := by
    simpa [phi, c0] using
      (restartFourPhaseCoordinateMap_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hphiLineRaw : HasDerivAt (fun s ↦ phi (line s))
      ((fderiv ℝ phi c0) v) 0 := by
    exact hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
  have hphiLine : HasDerivAt (fun s ↦ phi (line s)) target 0 := by
    simpa [phi, c0, target] using (hv ▸ hphiLineRaw)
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
    simp [line, c0, restartFourPhaseCoefficientBase, hva]
  have hcoeffLine : HasDerivAt (fun s ↦ (line s).2) v.2 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).mul_const (v.2 j)).const_add
        (c0.2 j)
  have hbAnalytic : AnalyticAt ℝ bcoeff c0 := by
    simpa [bcoeff, c0] using
      (restartFourPhasePartnerLowerCoefficients_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hbLineRaw :=
    hbAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline0.symm
  have hbLine : HasDerivAt (fun s ↦ bcoeff (line s)) db 0 := by
    change HasDerivAt (bcoeff ∘ line) db 0
    simpa only [db] using hbLineRaw
  have hA0 : generalMonicPolynomial 4 (line 0).2 = restartFourP := by
    rw [hline0]
    simp [c0]
  have hB0 : generalMonicPolynomial 4 (bcoeff (line 0)) =
      restartFourQ q := by
    rw [hline0]
    rw [← restartFourPhaseCoefficientPartner_eq_generalMonicPolynomial]
    simpa [c0] using
      (restartFourPhaseCoefficientPartner_base_eq_Q
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hphiBase : phi c0 =
      (a, ![0, restartFourC, (restartFourH d q).coeff 0,
        (restartFourH d q).coeff 1]) := by
    simpa [phi, c0] using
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
    have hlineT : Tendsto line (nhds (0 : ℝ)) (nhds c0) := by
      simpa [hline0] using hline.continuousAt.tendsto
    simpa [phi, c0] using hlineT.eventually hlocal
  let productJet : ℝ :=
    delta.eval x * (deltaH1 * x + deltaH0) + deltaC +
      u * (delta.eval x - delta.eval a) / (x - a)
  have hrecTarget : HasDerivAt
      (fun s : ℝ ↦
        (restartFourPhaseCoordinateReconstruction d q
          (phi c0 + s • target)).eval x)
      ((x - a) * productJet) 0 := by
    have hexplicit : (fun s : ℝ ↦
        (restartFourPhaseCoordinateReconstruction d q
          (phi c0 + s • target)).eval x) =
      fun s ↦
        (restartFourPhaseCoordinateReconstruction d q (phi c0)).eval x +
          s * ((x - a) * productJet) := by
      funext s
      rw [hphiBase]
      simp [restartFourPhaseCoordinateReconstruction,
        target, productJet, delta]
      have hne : x - a ≠ 0 := sub_ne_zero.mpr hxa
      field_simp [hne]
      ring
    rw [hexplicit]
    simpa using
      ((hasDerivAt_id' (0 : ℝ)).mul_const ((x - a) * productJet)).const_add
        ((restartFourPhaseCoordinateReconstruction d q (phi c0)).eval x)
  have hrecActual : HasDerivAt
      (fun s : ℝ ↦
        (restartFourPhaseCoordinateReconstruction d q
          (phi (line s))).eval x)
      ((x - a) * productJet) 0 := by
    let recEval : RestartFourPhaseCoefficientState → ℝ := fun y ↦
      (restartFourPhaseCoordinateReconstruction d q y).eval x
    have hrecDiff : DifferentiableAt ℝ recEval (phi c0) :=
      (restartFourPhaseCoordinateReconstruction_eval_analyticAt
        d q x (phi c0)).differentiableAt
    have hactualRaw : HasDerivAt (recEval ∘ fun s ↦ phi (line s))
        ((fderiv ℝ recEval (phi c0)) target) 0 := by
      exact hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hphiLine
        (by rw [hline0])
    have htargetLine : HasDerivAt
        (fun s : ℝ ↦ phi c0 + s • target) target 0 := by
      simpa using
        ((hasDerivAt_id (x := (0 : ℝ))).smul_const target).const_add (phi c0)
    have htargetRaw : HasDerivAt
        (recEval ∘ fun s : ℝ ↦ phi c0 + s • target)
        ((fderiv ℝ recEval (phi c0)) target) 0 := by
      exact hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 htargetLine (by simp)
    have hderivEq := htargetRaw.unique hrecTarget
    exact hactualRaw.congr_deriv hderivEq
  have hfactorActual : HasDerivAt
      (fun s : ℝ ↦
        (restartFourPhaseFactorProduct (line s).1
          (generalMonicPolynomial 4 (line s).2)
          (restartFourPhaseCoefficientPartner d q (line s))).eval x)
      ((x - a) * productJet) 0 :=
    hrecActual.congr_of_eventuallyEq (by
      filter_upwards [hlocalLine] with s hs
      exact (congrArg (fun R : ℝ[X] ↦ R.eval x) hs).symm)
  have hAeval := HasDerivAt.generalMonicPolynomial_four_eval hcoeffLine x
  have hBeval := HasDerivAt.generalMonicPolynomial_four_eval hbLine x
  have hproductRaw := hAeval.mul hBeval
  change HasDerivAt product _ 0 at hproductRaw
  rw [hA0, hB0] at hproductRaw
  let rawProductJet : ℝ :=
    (restartFourLowerVariationPolynomial v.2).eval x *
        (restartFourQ q).eval x +
      restartFourP.eval x *
        (restartFourLowerVariationPolynomial db).eval x
  have hscaled := hproductRaw.const_mul (x - a)
  have hscaled' : HasDerivAt
      (fun s ↦ (x - a) * product s)
      ((x - a) * rawProductJet) 0 := by
    simpa only [rawProductJet] using hscaled
  have hfactorFormula : (fun s : ℝ ↦
      (restartFourPhaseFactorProduct (line s).1
        (generalMonicPolynomial 4 (line s).2)
        (restartFourPhaseCoefficientPartner d q (line s))).eval x) =
      fun s ↦ (x - a) * product s := by
    funext s
    simp [restartFourPhaseFactorProduct,
      restartFourPhaseCoefficientPartner_eq_generalMonicPolynomial,
      bcoeff, product, hrootLine, eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [hfactorFormula] at hfactorActual
  have hscaledDirect : HasDerivAt (fun s ↦ (x - a) * product s)
      ((x - a) * productJet) 0 := hfactorActual
  have hproductDeriv : rawProductJet = productJet := by
    have hne : x - a ≠ 0 := sub_ne_zero.mpr hxa
    exact mul_left_cancel₀ hne (hscaled'.unique hscaledDirect)
  have hproduct : HasDerivAt product productJet 0 := by
    exact hproductRaw.congr_deriv hproductDeriv
  have hproduct0 : product 0 = -restartFourC := by
    dsimp only [product]
    rw [hA0, hB0]
    exact restartFour_externalRoot_product_eq_neg_C hplus h
  let factorCurve : ℝ → ℝ := fun s ↦ (phi (line s)).2 1
  have hfactorCurve : HasDerivAt factorCurve deltaC 0 := by
    have hsnd := (hasFDerivAt_snd (p := phi (line 0))).comp_hasDerivAt 0 hphiLine
    have hcoord := hasDerivAt_pi.1 hsnd 1
    simpa [factorCurve, target] using hcoord
  have hfactor0 : factorCurve 0 = restartFourC := by
    dsimp only [factorCurve]
    rw [hline0, hphiBase]
    rfl
  have hratio := hproduct.div hfactorCurve (by
    rw [hfactor0]
    norm_num [restartFourC])
  have hsq := hratio.pow 2
  have hmultiplier : HasDerivAt
      (fun s : ℝ ↦ restartFourPhaseExternalMultiplier d q h (line s))
      ((-2 / restartFourC) * (productJet + deltaC)) 0 := by
    apply hsq.congr_deriv
    simp only [Pi.div_apply, hproduct0, hfactor0]
    norm_num [restartFourC]
    ring
  apply hmultiplier.congr_deriv
  dsimp only [productJet, x, delta]
  simp [restartFourEll, restartFourDApply]
  have hne : restartFourExternalRoot d q h - a ≠ 0 :=
    sub_ne_zero.mpr hxa
  field_simp [hne]
  ring

end

end ProofProject
