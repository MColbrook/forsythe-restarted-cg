module

public import ProofProject.RestartFourCurrentParametricExternalMultiplier
public import ProofProject.RestartFourCurrentExternalMultiplierJet

@[expose] public section


/-!
# The first jet of the normalized external multiplier

The phase-coordinate multiplier used in divides by the square of the
factor coordinate. The probability return instead divides by the
total two-block shape. These denominators agree to first order at the
fixed sheet. This file proves that fact directly and transfers the already
computed multiplier jet to the normalized multiplier.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

local notation "RestartFourCoreWeight" => (Fin 6 → ℝ)
local notation "RestartFourState" => (Fin 7 → ℝ)

set_option maxHeartbeats 8000000

/-- The normalized multiplier is one on every regular point of the
moving fixed sheet. -/
theorem restartFourPhaseNormalizedExternalMultiplier_base
    {d : RestartFourAlgebraicData} {q a : ℝ} (h : Fin 2)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightQ d q a)).det ≠ 0) :
    restartFourPhaseNormalizedExternalMultiplier d q h
        (restartFourPhaseCoefficientBase a) = 1 := by
  let c₀ := restartFourPhaseCoefficientBase a
  let w := restartFourWeightP d q a
  have hw : restartFourPhaseCoefficientChartToWeight d q c₀ = w := by
    change restartFourPhaseCoefficientWeight d q c₀.1
      (generalMonicPolynomial 4 c₀.2) = w
    rw [show c₀.1 = a by rfl,
      show generalMonicPolynomial 4 c₀.2 = restartFourP by
        simpa only [c₀] using restartFourPhaseCoefficientBase_polynomial a]
    exact (restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).2
  have hpartner : restartFourPhaseCoefficientPartner d q c₀ =
      restartFourQ q := by
    simpa only [c₀] using
      restartFourPhaseCoefficientPartner_base_eq_Q
        (d := d) (q := q) (a := a) hfactor hcore hdetQ
  have hden : (∑ i : Fin 6, w i *
      (restartFourP.eval (restartFourCoreRoot d q i) *
        (restartFourQ q).eval (restartFourCoreRoot d q i)) ^ 2) =
      restartFourC ^ 2 := by
    calc
      _ = ∑ i : Fin 6, w i * restartFourC ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [restartFour_coreRoot_product_eq_C hfactor i]
      _ = restartFourC ^ 2 := by
        rw [← Finset.sum_mul, restartFourWeightP_sum_eq_one hcore,
          one_mul]
  have hprod := restartFour_externalRoot_product_eq_neg_C hplus h
  simp only [restartFourPhaseNormalizedExternalMultiplier, c₀,
    restartFourPhaseCoefficientBase_polynomial, hw, hpartner]
  rw [hprod, hden]
  norm_num [restartFourC]

/-- At a core node, differentiating the exact factor reconstruction gives
the product jet needed to differentiate the total two-block shape. -/
theorem hasDerivAt_restartFourPhase_coreProduct_of_phaseJet
    {d : RestartFourAlgebraicData} {q a u deltaC deltaH0 deltaH1 : ℝ}
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0)
    {v : RestartFourPhaseCoefficientState}
    (hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a)) v =
        (0, ![u, deltaC, deltaH0, deltaH1]))
    (i : Fin 6)
    (hxia : restartFourCoreRoot d q i ≠ a) :
    HasDerivAt
      (fun s : ℝ ↦
        (generalMonicPolynomial 4
            ((restartFourPhaseCoefficientBase a + s • v).2)).eval
              (restartFourCoreRoot d q i) *
          (restartFourPhaseCoefficientPartner d q
            (restartFourPhaseCoefficientBase a + s • v)).eval
              (restartFourCoreRoot d q i))
      (deltaC -
        (restartFourDelta d q).eval a * u /
          (restartFourCoreRoot d q i - a)) 0 := by
  let c₀ := restartFourPhaseCoefficientBase a
  let phi := restartFourPhaseCoordinateMap d q
  let target : RestartFourPhaseCoefficientState :=
    (0, ![u, deltaC, deltaH0, deltaH1])
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  let bcoeff := restartFourPhasePartnerLowerCoefficients d q
  let db : Fin 4 → ℝ := (fderiv ℝ bcoeff c₀) v
  let xi := restartFourCoreRoot d q i
  let product : ℝ → ℝ := fun s ↦
    (generalMonicPolynomial 4 (line s).2).eval xi *
      (generalMonicPolynomial 4 (bcoeff (line s))).eval xi
  have hline₀ : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hphiAnalytic : AnalyticAt ℝ phi c₀ := by
    simpa [phi, c₀] using
      (restartFourPhaseCoordinateMap_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  have hphiLineRaw : HasDerivAt (fun s ↦ phi (line s))
      ((fderiv ℝ phi c₀) v) 0 :=
    hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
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
    have ht : Tendsto line (nhds (0 : ℝ)) (nhds c₀) := by
      simpa only [hline₀] using hline.continuousAt.tendsto
    simpa [phi, c₀] using ht.eventually hlocal
  have hphiBase : phi c₀ =
      (a, ![0, restartFourC, (restartFourH d q).coeff 0,
        (restartFourH d q).coeff 1]) := by
    simpa [phi, c₀] using
      (restartFourPhaseCoordinateMap_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQ)
  let recEval : RestartFourPhaseCoefficientState → ℝ := fun y ↦
    (restartFourPhaseCoordinateReconstruction d q y).eval xi
  have hrecDiff : DifferentiableAt ℝ recEval (phi c₀) :=
    (restartFourPhaseCoordinateReconstruction_eval_analyticAt
      d q xi (phi c₀)).differentiableAt
  have hrecActualRaw : HasDerivAt
      (recEval ∘ fun s ↦ phi (line s))
      ((fderiv ℝ recEval (phi c₀)) target) 0 :=
    hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hphiLine (by rw [hline₀])
  let targetLine : ℝ → RestartFourPhaseCoefficientState :=
    fun s ↦ phi c₀ + s • target
  have htargetLine : HasDerivAt targetLine target 0 := by
    simpa [targetLine] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const target).const_add
        (phi c₀)
  have hrecTargetRaw : HasDerivAt (recEval ∘ targetLine)
      ((fderiv ℝ recEval (phi c₀)) target) 0 :=
    hrecDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 htargetLine (by simp [targetLine])
  let slope := deltaC * (xi - a) - (restartFourDelta d q).eval a * u
  have htargetFun : (recEval ∘ targetLine) =
      fun s ↦ recEval (phi c₀) + s * slope := by
    funext s
    simp [recEval, targetLine, slope, target,
      restartFourPhaseCoordinateReconstruction]
    rw [hphiBase]
    have hdeltaXi : (restartFourDelta d q).eval xi = 0 := by
      simpa only [xi] using restartFourDelta_eval_coreRoot d q i
    rw [hdeltaXi]
    ring
  have hrecTargetExplicit : HasDerivAt (recEval ∘ targetLine) slope 0 := by
    rw [htargetFun]
    simpa using
      ((hasDerivAt_id' (0 : ℝ)).mul_const slope).const_add
        (recEval (phi c₀))
  have hrecActual : HasDerivAt
      (recEval ∘ fun s ↦ phi (line s)) slope 0 :=
    hrecActualRaw.congr_deriv (hrecTargetRaw.unique hrecTargetExplicit)
  have hfactorActual : HasDerivAt
      (fun s ↦
        (restartFourPhaseFactorProduct (line s).1
          (generalMonicPolynomial 4 (line s).2)
          (restartFourPhaseCoefficientPartner d q (line s))).eval xi)
      slope 0 := by
    apply hrecActual.congr_of_eventuallyEq
    filter_upwards [hlocalLine] with s hs
    exact (congrArg (fun R : ℝ[X] ↦ R.eval xi) hs).symm
  have hAeval := HasDerivAt.generalMonicPolynomial_four_eval hcoeffLine xi
  have hBeval := HasDerivAt.generalMonicPolynomial_four_eval hbLine xi
  have hproductRaw := hAeval.mul hBeval
  change HasDerivAt product _ 0 at hproductRaw
  rw [hA₀, hB₀] at hproductRaw
  have hscaled := hproductRaw.const_mul (xi - a)
  have hfactorFormula : (fun s ↦
      (restartFourPhaseFactorProduct (line s).1
        (generalMonicPolynomial 4 (line s).2)
        (restartFourPhaseCoefficientPartner d q (line s))).eval xi) =
      fun s ↦ (xi - a) * product s := by
    funext s
    simp [restartFourPhaseFactorProduct,
      restartFourPhaseCoefficientPartner_eq_generalMonicPolynomial,
      bcoeff, product, hrootLine, eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [hfactorFormula] at hfactorActual
  exact hproductRaw.congr_deriv <| by
    have hne : xi - a ≠ 0 := sub_ne_zero.mpr hxia
    apply mul_left_cancel₀ hne
    calc
      (xi - a) *
          ((restartFourLowerVariationPolynomial v.2).eval xi *
              (restartFourQ q).eval xi +
            restartFourP.eval xi *
              (restartFourLowerVariationPolynomial db).eval xi) = slope :=
        hscaled.unique hfactorActual
      _ = (xi - a) *
          (deltaC - (restartFourDelta d q).eval a * u / (xi - a)) := by
            dsimp only [slope]
            field_simp [hne]

/-- The total two-block shape has the same first jet as the square
of the factor coordinate. -/
theorem hasDerivAt_restartFourPhase_twoBlockShapeSum_of_phaseJet
    {d : RestartFourAlgebraicData} {q a u deltaC deltaH0 deltaH1 : ℝ}
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightQ d q a)).det ≠ 0)
    {v : RestartFourPhaseCoefficientState}
    (hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a)) v =
        (0, ![u, deltaC, deltaH0, deltaH1]))
    (hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a) :
    HasDerivAt
      (fun s : ℝ ↦
        let c := restartFourPhaseCoefficientBase a + s • v
        let w := restartFourPhaseCoefficientChartToWeight d q c
        let A := generalMonicPolynomial 4 c.2
        let B := restartFourPhaseCoefficientPartner d q c
        ∑ i : Fin 6, w i *
          (A.eval (restartFourCoreRoot d q i) *
            B.eval (restartFourCoreRoot d q i)) ^ 2)
      (2 * restartFourC * deltaC) 0 := by
  let c₀ := restartFourPhaseCoefficientBase a
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  let weight := restartFourPhaseCoefficientChartToWeight d q
  let w₀ : RestartFourCoreWeight := weight c₀
  let z : RestartFourCoreWeight := (fderiv ℝ weight c₀) v
  have hraw := (restartFourPhaseCoefficientWeight_P_eq_weightP
    (d := d) (q := q) (a := a) hfactor hcore).1
  have hweight₀ : w₀ = restartFourWeightP d q a := by
    change restartFourPhaseCoefficientWeight d q c₀.1
      (generalMonicPolynomial 4 c₀.2) = _
    rw [show c₀.1 = a by rfl,
      show generalMonicPolynomial 4 c₀.2 = restartFourP by
        simpa only [c₀] using restartFourPhaseCoefficientBase_polynomial a]
    exact
      (restartFourPhaseCoefficientWeight_P_eq_weightP
        (d := d) (q := q) (a := a) hfactor hcore).2
  have hPne (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 := by
    have hp := restartFour_coreRoot_product_eq_C hfactor i
    intro hz
    rw [hz, zero_mul] at hp
    have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
    exact hC hp.symm
  have hweightAnalytic : AnalyticAt ℝ weight c₀ := by
    exact restartFourPhaseCoefficientChartToWeight_analyticAt
      hcore (by simpa only [c₀,
        restartFourPhaseCoefficientBase_polynomial] using hPne)
      (by
        rw [show c₀.1 = a by rfl,
          show generalMonicPolynomial 4 c₀.2 = restartFourP by
            simpa only [c₀] using restartFourPhaseCoefficientBase_polynomial a]
        have hn : restartFourPhaseCoefficientNormalizer d q a restartFourP ≠ 0 := by
          rw [hraw]
          norm_num [restartFourC]
        intro hs
        rw [restartFourPhaseCoefficientNormalizer, hs, inv_zero] at hn
        exact hn rfl)
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hline₀ : line 0 = c₀ := by simp [line]
  have hw : HasDerivAt (fun s ↦ weight (line s)) z 0 := by
    change HasDerivAt (weight ∘ line) z 0
    simpa [z] using
      hweightAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hline₀.symm
  have hsumZ : ∑ i : Fin 6, z i = 0 := by
    have hcoord (i : Fin 6) :
        HasDerivAt (fun s ↦ weight (line s) i) (z i) 0 := by
      have hi := (hasFDerivAt_pi'.1 hw.hasFDerivAt i).hasDerivAt
      simpa only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        ContinuousLinearMap.proj_apply] using hi
    have hsumDeriv := HasDerivAt.sum
      (u := (Finset.univ : Finset (Fin 6))) (fun i _ ↦ hcoord i)
    have hrawSumContinuous : ContinuousAt
        (fun s : ℝ ↦ ∑ i : Fin 6,
          restartFourPhaseCoefficientRawWeight d q
            (line s).1 (generalMonicPolynomial 4 (line s).2) i) 0 := by
      have heval (i : Fin 6) : AnalyticAt ℝ
          (fun c : RestartFourPhaseCoefficientState ↦
            (generalMonicPolynomial 4 c.2).eval
              (restartFourCoreRoot d q i)) c₀ := by
        simp only [generalMonicPolynomial_eval, generalMonicEval,
          lowerPolynomialEval]
        apply analyticAt_const.add
        apply Finset.univ.analyticAt_fun_sum
        intro j _
        let proj : (Fin 4 → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) j
        have hc : AnalyticAt ℝ
            (fun c : RestartFourPhaseCoefficientState ↦ c.2 j) c₀ := by
          change AnalyticAt ℝ (proj ∘ Prod.snd) c₀
          exact (proj.analyticAt _).comp analyticAt_snd
        exact hc.mul analyticAt_const
      have hrawCoord (i : Fin 6) : AnalyticAt ℝ
          (fun c : RestartFourPhaseCoefficientState ↦
            restartFourPhaseCoefficientRawWeight d q c.1
              (generalMonicPolynomial 4 c.2) i) c₀ := by
        unfold restartFourPhaseCoefficientRawWeight
        exact (analyticAt_const.sub analyticAt_fst).div
          ((heval i).mul analyticAt_const)
          (mul_ne_zero (by simpa only [c₀,
            restartFourPhaseCoefficientBase_polynomial] using hPne i)
            (restartFourDelta_derivative_coreRoot_ne_zero hcore i))
      have hsumAnalytic : AnalyticAt ℝ
          (fun c : RestartFourPhaseCoefficientState ↦
            ∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d q c.1
              (generalMonicPolynomial 4 c.2) i) c₀ :=
        Finset.univ.analyticAt_fun_sum fun i _ ↦ hrawCoord i
      change ContinuousAt
        ((fun c : RestartFourPhaseCoefficientState ↦
          ∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d q c.1
            (generalMonicPolynomial 4 c.2) i) ∘ line) 0
      exact hsumAnalytic.continuousAt.comp_of_eq
        hline.continuousAt hline₀
    have hrawSumZero : (∑ i : Fin 6, restartFourPhaseCoefficientRawWeight d q
        (line 0).1 (generalMonicPolynomial 4 (line 0).2) i) ≠ 0
        := by
      rw [hline₀]
      rw [show c₀.1 = a by rfl,
        show generalMonicPolynomial 4 c₀.2 = restartFourP by
          simpa only [c₀] using restartFourPhaseCoefficientBase_polynomial a]
      have hn : restartFourPhaseCoefficientNormalizer d q a restartFourP ≠ 0 := by
        rw [hraw]
        norm_num [restartFourC]
      intro hs
      rw [restartFourPhaseCoefficientNormalizer, hs, inv_zero] at hn
      exact hn rfl
    have heq : (∑ i : Fin 6, fun s ↦ weight (line s) i) =ᶠ[nhds 0]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hrawSumContinuous.eventually_ne hrawSumZero] with s hs
      simpa only [Finset.sum_apply, weight,
        restartFourPhaseCoefficientChartToWeight] using
        restartFourPhaseCoefficientWeight_sum_eq_one hs
    have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 :=
      hasDerivAt_const 0 1
    exact hsumDeriv.unique (hconst.congr_of_eventuallyEq heq)
  have hsumKernel : ∑ i : Fin 6,
      w₀ i / (restartFourCoreRoot d q i - a) = 0 := by
    let Q := restartFourQ q
    have hQdegree : Q.natDegree < 5 := by
      rw [(restartFourQ_isMonicOfDegree q).natDegree_eq]
      norm_num
    have hlag := sum_eval_div_nodal_derivative_eq_zero
      (restartFourCoreRoot d q) hcore hQdegree
    have hlag' : ∑ i : Fin 6,
        Q.eval (restartFourCoreRoot d q i) /
          (restartFourDelta d q).derivative.eval
            (restartFourCoreRoot d q i) = 0 := by
      simpa [restartFourDelta, Lagrange.nodal, Q] using hlag
    rw [hweight₀]
    calc
      (∑ i : Fin 6, restartFourWeightP d q a i /
          (restartFourCoreRoot d q i - a)) =
          ∑ i : Fin 6,
            (restartFourQ q).eval (restartFourCoreRoot d q i) /
              (restartFourDelta d q).derivative.eval
                (restartFourCoreRoot d q i) := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [restartFourWeightP]
            field_simp [sub_ne_zero.mpr (hroot_ne i)]
      _ = 0 := hlag'
  have hshape (i : Fin 6) : HasDerivAt
      (fun s ↦
        weight (line s) i *
          ((generalMonicPolynomial 4 (line s).2).eval
              (restartFourCoreRoot d q i) *
            (restartFourPhaseCoefficientPartner d q (line s)).eval
              (restartFourCoreRoot d q i)) ^ 2)
      (z i * restartFourC ^ 2 +
        w₀ i * (2 * restartFourC *
          (deltaC - (restartFourDelta d q).eval a * u /
            (restartFourCoreRoot d q i - a)))) 0 := by
    have hwi : HasDerivAt (fun s ↦ weight (line s) i) (z i) 0 := by
      have hi := (hasFDerivAt_pi'.1 hw.hasFDerivAt i).hasDerivAt
      simpa only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul,
        ContinuousLinearMap.proj_apply] using hi
    have hp : HasDerivAt
        (fun s ↦
          (generalMonicPolynomial 4 (line s).2).eval
              (restartFourCoreRoot d q i) *
            (restartFourPhaseCoefficientPartner d q (line s)).eval
              (restartFourCoreRoot d q i))
        (deltaC - (restartFourDelta d q).eval a * u /
          (restartFourCoreRoot d q i - a)) 0 := by
      simpa only [line, c₀] using
        hasDerivAt_restartFourPhase_coreProduct_of_phaseJet
          hroot hfactor hcore hdetQ hv i (hroot_ne i)
    have hprod₀ :
        (generalMonicPolynomial 4 (line 0).2).eval
              (restartFourCoreRoot d q i) *
            (restartFourPhaseCoefficientPartner d q (line 0)).eval
              (restartFourCoreRoot d q i) = restartFourC := by
      rw [hline₀]
      simp only [c₀, restartFourPhaseCoefficientBase_polynomial]
      rw [restartFourPhaseCoefficientPartner_base_eq_Q
        hfactor hcore hdetQ]
      exact restartFour_coreRoot_product_eq_C hfactor i
    have ht := hwi.mul (hp.pow 2)
    apply ht.congr_deriv
    have hprodPow₀ :
        ((fun s ↦
          (generalMonicPolynomial 4 (line s).2).eval
              (restartFourCoreRoot d q i) *
            (restartFourPhaseCoefficientPartner d q (line s)).eval
              (restartFourCoreRoot d q i)) ^ 2) 0 = restartFourC ^ 2 := by
      exact congrArg (fun x : ℝ ↦ x ^ 2) hprod₀
    rw [hprodPow₀, show weight (line 0) i = w₀ i by rw [hline₀]]
    rw [hprod₀]
    ring
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 6)))
    (fun i _ ↦ hshape i)
  apply hsum.congr_deriv
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    hsumZ, zero_mul, zero_add]
  have hsumW : ∑ i : Fin 6, w₀ i = 1 := by
    rw [hweight₀]
    exact restartFourWeightP_sum_eq_one hcore
  rw [show (∑ i : Fin 6,
      w₀ i * (2 * restartFourC *
        (deltaC - (restartFourDelta d q).eval a * u /
          (restartFourCoreRoot d q i - a)))) =
      2 * restartFourC * deltaC * (∑ i : Fin 6, w₀ i) -
        2 * restartFourC * ((restartFourDelta d q).eval a * u) *
          (∑ i : Fin 6,
            w₀ i / (restartFourCoreRoot d q i - a)) by
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring]
  rw [hsumW, hsumKernel]
  ring

/-- The normalized multiplier has exactly the first jet. -/
theorem hasDerivAt_restartFourPhaseNormalizedExternalMultiplier_of_phaseJet
    {d : RestartFourAlgebraicData} {q a u deltaC deltaH0 deltaH1 : ℝ}
    {h : Fin 2}
    (hq : q ∈ restartFourQInterval)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightQ d q a)).det ≠ 0)
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hexternal_ne : restartFourExternalRoot d q h ≠ a)
    {v : RestartFourPhaseCoefficientState}
    (hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a)) v =
        (0, ![u, deltaC, deltaH0, deltaH1])) :
    HasDerivAt
      (fun s : ℝ ↦ restartFourPhaseNormalizedExternalMultiplier d q h
        (restartFourPhaseCoefficientBase a + s • v))
      (restartFourEll d q a h * u +
        restartFourDApply d q h ![deltaC, deltaH0, deltaH1]) 0 := by
  let c₀ := restartFourPhaseCoefficientBase a
  let phi := restartFourPhaseCoordinateMap d q
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  let factorCurve : ℝ → ℝ := fun s ↦ (phi (line s)).2 1
  let shapeSum : ℝ → ℝ := fun s ↦
    let c := line s
    let w := restartFourPhaseCoefficientChartToWeight d q c
    let A := generalMonicPolynomial 4 c.2
    let B := restartFourPhaseCoefficientPartner d q c
    ∑ i : Fin 6, w i *
      (A.eval (restartFourCoreRoot d q i) *
        B.eval (restartFourCoreRoot d q i)) ^ 2
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hline₀ : line 0 = c₀ := by simp [line]
  have hphiLineRaw :=
    (restartFourPhaseCoordinateMap_analyticAt_base hfactor hcore hdetQ
      ).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hline₀.symm
  have hphiLine : HasDerivAt (fun s ↦ phi (line s))
      (0, ![u, deltaC, deltaH0, deltaH1]) 0 := by
    simpa [phi, c₀] using hv ▸ hphiLineRaw
  have hfactorCurve : HasDerivAt factorCurve deltaC 0 := by
    have hsnd := (hasFDerivAt_snd (p := phi (line 0))).comp_hasDerivAt
      0 hphiLine
    have hc := hasDerivAt_pi.1 hsnd 1
    simpa [factorCurve] using hc
  have hfactor₀ : factorCurve 0 = restartFourC := by
    simp only [factorCurve, hline₀]
    rw [show phi c₀ =
        (a, ![0, restartFourC, (restartFourH d q).coeff 0,
          (restartFourH d q).coeff 1]) by
      simpa [phi, c₀] using
        restartFourPhaseCoordinateMap_base hfactor hcore hdetQ]
    rfl
  have hfactorSq : HasDerivAt (fun s ↦ factorCurve s ^ 2)
      (2 * restartFourC * deltaC) 0 := by
    have ht := hfactorCurve.pow 2
    apply ht.congr_deriv
    rw [hfactor₀]
    ring
  have hden : HasDerivAt shapeSum (2 * restartFourC * deltaC) 0 := by
    simpa only [shapeSum, line, c₀] using
      hasDerivAt_restartFourPhase_twoBlockShapeSum_of_phaseJet
        hroot hfactor hcore hdetP hdetQ hv hroot_ne
  have hden₀ : shapeSum 0 = restartFourC ^ 2 := by
    let w := restartFourWeightP d q a
    have hw : restartFourPhaseCoefficientChartToWeight d q c₀ = w := by
      change restartFourPhaseCoefficientWeight d q c₀.1
        (generalMonicPolynomial 4 c₀.2) = w
      rw [show c₀.1 = a by rfl,
        show generalMonicPolynomial 4 c₀.2 = restartFourP by
          simpa only [c₀] using restartFourPhaseCoefficientBase_polynomial a]
      exact
        (restartFourPhaseCoefficientWeight_P_eq_weightP
          (d := d) (q := q) (a := a) hfactor hcore).2
    simp only [shapeSum, line, zero_smul, add_zero, c₀, hw,
      restartFourPhaseCoefficientBase_polynomial]
    rw [restartFourPhaseCoefficientPartner_base_eq_Q hfactor hcore hdetQ]
    calc
      (∑ i : Fin 6, w i *
          (restartFourP.eval (restartFourCoreRoot d q i) *
            (restartFourQ q).eval (restartFourCoreRoot d q i)) ^ 2) =
          ∑ i : Fin 6, w i * restartFourC ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            rw [restartFour_coreRoot_product_eq_C hfactor i]
      _ = restartFourC ^ 2 := by
        rw [← Finset.sum_mul, restartFourWeightP_sum_eq_one hcore,
          one_mul]
  have hratio : HasDerivAt
      (fun s ↦ factorCurve s ^ 2 / shapeSum s) 0 0 := by
    have ht := hfactorSq.div hden (by
      rw [hden₀]
      exact pow_ne_zero 2 (by norm_num [restartFourC]))
    apply ht.congr_deriv
    rw [hfactor₀, hden₀]
    field_simp [show restartFourC ≠ 0 by norm_num [restartFourC]]
    ring
  have hold := hasDerivAt_restartFourPhaseExternalMultiplier_of_phaseJet
    hq hplus hfactor hcore hdetQ hexternal_ne
      hv
  have hold₀ : restartFourPhaseExternalMultiplier d q h (line 0) = 1 := by
    rw [hline₀]
    exact restartFourPhaseExternalMultiplier_base h hplus hfactor hcore hdetQ
  have hmul := hold.mul hratio
  have heq : (fun s ↦ restartFourPhaseExternalMultiplier d q h (line s) *
      (factorCurve s ^ 2 / shapeSum s)) =ᶠ[nhds 0]
      fun s ↦ restartFourPhaseNormalizedExternalMultiplier d q h (line s) := by
    have hc : ContinuousAt factorCurve 0 := hfactorCurve.continuousAt
    have hC₀ : factorCurve 0 ≠ 0 := by
      rw [hfactor₀]
      norm_num [restartFourC]
    filter_upwards [hc.eventually_ne hC₀] with s hC
    have hC' : (restartFourPhaseCoordinateMap d q (c₀ + s • v)).2 1 ≠ 0 := by
      simpa only [factorCurve, phi, line] using hC
    simp only [restartFourPhaseExternalMultiplier,
      restartFourPhaseNormalizedExternalMultiplier, factorCurve, shapeSum,
      phi, line]
    field_simp [hC']
  apply (hmul.congr_of_eventuallyEq heq.symm).congr_deriv
  rw [hold₀, hfactor₀, hden₀]
  field_simp [show restartFourC ≠ 0 by norm_num [restartFourC]]
  ring

/-- Complete weight-one differential of the normalized multiplier
in the current scalar chart. -/
theorem fderiv_restartFourCurrentPhysicalExternalMultiplier_apply
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) (h : Fin 2)
    (u deltaC deltaH0 deltaH1 : ℝ) :
    (fderiv ℝ (fun z ↦
      restartFourCurrentPhysicalExternalMultiplier d hd d.qStar z h)
      (restartFourLeadingEquilibrium d d.qStar))
        ![0, u, deltaC, deltaH0, deltaH1, 0, 0] =
      restartFourEll d d.qStar (d.alpha d.qStar) h * u +
        restartFourDApply d d.qStar h ![deltaC, deltaH0, deltaH1] := by
  let q := d.qStar
  let a := d.alpha q
  let c₀ := restartFourPhaseCoefficientBase a
  let target : RestartFourPhaseCoefficientState :=
    (0, ![u, deltaC, deltaH0, deltaH1])
  have hq : q ∈ restartFourQInterval := by
    simpa only [q] using hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 q hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hdata.1.1.comp hcoreIndex).injective
  have hdetP := restartFourWeightP_momentGram_det_ne_zero_of_certificate hd hq
  have hdetQ := restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  let L := restartFourPhaseCoordinateLinearEquiv hq hdata.2.2.1 hcore hdetQ
  let v : RestartFourPhaseCoefficientState := L.symm target
  have hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q) c₀) v =
      target := by
    rw [← restartFourPhaseCoordinateLinearEquiv_toContinuousLinearMap
      hq hdata.2.2.1 hcore hdetQ]
    simp [L, v]
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  let phaseCurve : ℝ → RestartFourPhaseCoefficientState :=
    restartFourPhaseCoordinateMap d q ∘ line
  let scalarCurve : ℝ → RestartFourState := fun s ↦
    restartFourCurrentIntrinsicRawToScalarState d q
      (restartFourIntrinsicStateOfPhaseExternal (phaseCurve s) ![0, 0])
  let base := restartFourLeadingEquilibrium d q
  let direction : RestartFourState :=
    ![0, u, deltaC, deltaH0, deltaH1, 0, 0]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hlineZero : line 0 = c₀ := by simp [line]
  have hphase : HasDerivAt phaseCurve target 0 := by
    have ht := (restartFourPhaseCoordinateMap_analyticAt_base
      hdata.2.2.1 hcore hdetQ).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
    rw [hv] at ht
    simpa only [phaseCurve] using ht
  have hpacked := hasDerivAt_restartFourIntrinsicStateOfPhaseExternal_zero
    hphase (by rfl)
  have hscalar : HasDerivAt scalarCurve direction 0 := by
    have ht := hasDerivAt_restartFourCurrentIntrinsicRawToScalarState
      (d := d) (q := q) hpacked (by rfl)
    convert ht using 1
    ext i
    fin_cases i <;> simp [direction, target]
  have hscalarZero : scalarCurve 0 = base := by
    have hphaseBase := restartFourPhaseCoordinateMap_base
      (d := d) (q := q) (a := a) hdata.2.2.1 hcore hdetQ
    funext i
    fin_cases i <;>
      simp [scalarCurve, phaseCurve, line, c₀, base, q, a,
        restartFourLeadingEquilibrium,
        restartFourCurrentIntrinsicRawToScalarState,
        restartFourIntrinsicStateOfPhaseExternal, hphaseBase,
        restartFourPhaseIntrinsicBase]
  have hsource : (q, c₀) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source := by
    simpa only [q, a, c₀] using
      restartFourPhaseCoordinateJointBase_mem_source hd
  have hinverse :=
    restartFourCurrentPhaseCoordinateInverse_eventually_leftInv_line_of_source
      hd hsource v
  have hpairTendsto : Tendsto (fun s ↦ (q, line s)) (nhds (0 : ℝ))
      (nhds (q, c₀)) := by
    simpa only [hlineZero] using
      (continuousAt_const.prodMk hline.continuousAt).tendsto
  have hopen : ∀ᶠ s in nhds (0 : ℝ),
      RestartFourPhaseOpenTripleData d (q, line s) := by
    have ht := restartFourPhaseOpenTripleData_eventually hd
    have ht' : ∀ᶠ qc in nhds (q, c₀),
        RestartFourPhaseOpenTripleData d qc := by
      simpa only [q, a, c₀] using ht
    exact hpairTendsto.eventually ht'
  have heq :
      (fun s ↦ restartFourCurrentPhysicalExternalMultiplier d hd q
        (scalarCurve s) h) =ᶠ[nhds 0]
      fun s ↦ restartFourPhaseNormalizedExternalMultiplier d q h (line s) := by
    filter_upwards [hinverse, hopen] with s hs hregular
    have hraw : restartFourCurrentIntrinsicScalarToRawState d q
        (scalarCurve s) =
      restartFourIntrinsicStateOfPhaseExternal (phaseCurve s) ![0, 0] := by
      simp [scalarCurve]
    have hphaseState : restartFourIntrinsicPhaseState
        (restartFourCurrentIntrinsicScalarToRawState d q (scalarCurve s)) =
      restartFourPhaseCoordinateMap d q (line s) := by
      rw [hraw, restartFourIntrinsicPhaseState_stateOfPhaseExternal]
      rfl
    have hweight : restartFourCurrentIntrinsicScalarChartToWeight hd q
        (scalarCurve s) =
      restartFourEmbedCoreWeight
        (restartFourPhaseCoefficientChartToWeight d q (line s)) := by
      unfold restartFourCurrentIntrinsicScalarChartToWeight
      rw [restartFourCurrentIntrinsicChartToWeight_zeroExternal hd
        (z := restartFourCurrentIntrinsicScalarToRawState d q (scalarCurve s))]
      · rw [hphaseState, hs]
      · rw [hraw]
        rfl
      · rw [hraw]
        rfl
    unfold restartFourCurrentPhysicalExternalMultiplier
    rw [hweight]
    exact degreeFourNormalizedTwoStepMultiplier_embedCoefficientWeight
      h (hregular.twoStepRegular hd)
  have hroot (i : Fin 6) : AnalyticAt ℝ
      (fun q' ↦ restartFourCoreRoot d q' i) q := by
    simpa only [q] using restartFourCoreRoot_analyticAt_of_certificate hd i
  have hroot_ne (i : Fin 6) : restartFourCoreRoot d q i ≠ a := by
    simpa only [q, a] using
      restartFourCoreRoot_ne_alpha_of_certificate hd hq i
  have hxa : restartFourExternalRoot d q h ≠ a :=
    (hdata.2.2.2.2.2.2.1 a hdata.2.2.2.1 h).1
  have hexplicit :=
    hasDerivAt_restartFourPhaseNormalizedExternalMultiplier_of_phaseJet
      hq hdata.2.1 hdata.2.2.1 hcore hdetP hdetQ hroot hroot_ne hxa hv
  have hactualExplicit : HasDerivAt
      (fun s ↦ restartFourCurrentPhysicalExternalMultiplier d hd q
        (scalarCurve s) h)
      (restartFourEll d q a h * u +
        restartFourDApply d q h ![deltaC, deltaH0, deltaH1]) 0 :=
    hexplicit.congr_of_eventuallyEq heq
  have hdiff : DifferentiableAt ℝ
      (fun z ↦ restartFourCurrentPhysicalExternalMultiplier d hd q z h)
      base := by
    let insert : RestartFourState → ℝ × RestartFourState :=
      fun z ↦ (q, z)
    have hi : AnalyticAt ℝ insert base := analyticAt_const.prod analyticAt_id
    have hj := restartFourCurrentPhysicalExternalMultiplier_joint_analyticAt
      hd h
    have hc := hj.comp_of_eq hi (by simp [insert, q, base])
    change DifferentiableAt ℝ
      ((fun qz : ℝ × RestartFourState ↦
        restartFourCurrentPhysicalExternalMultiplier d hd qz.1 qz.2 h) ∘
          insert) base
    exact hc.differentiableAt
  have hchain : HasDerivAt
      (fun s ↦ restartFourCurrentPhysicalExternalMultiplier d hd q
        (scalarCurve s) h)
      ((fderiv ℝ (fun z ↦
        restartFourCurrentPhysicalExternalMultiplier d hd q z h)
          base) direction) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hscalar hscalarZero.symm
  have hunique := hchain.unique hactualExplicit
  simpa only [q, a, base, direction] using hunique

end

end ProofProject
