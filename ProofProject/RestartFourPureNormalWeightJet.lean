module

public import ProofProject.RestartFourPhasePureNormalDifferential

@[expose] public section


/-!
# The pure-normal two-block weight jet

The two-block weight derivative only involves the incoming phase polynomial
and its first canonical partner.  The coprime split from
`RestartFourPhasePureNormalDifferential` therefore determines the complete
core-weight derivative without differentiating a third phase polynomial.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

local notation "RestartFourCoreWeight" => (Fin 6 → ℝ)

/-- The unnormalised two-block return shape along a coefficient line,
divided by its fixed-sheet value `C²`. -/
def restartFourPureNormalReturnShapeCurve
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c₀ v : RestartFourPhaseCoefficientState) (s : ℝ) :
    RestartFourCoreWeight :=
  let c := c₀ + s • v
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhaseCoefficientPartner d q c
  let w := restartFourPhaseCoefficientChartToWeight d q c
  fun i ↦ w i * (A.eval (restartFourCoreRoot d q i) *
    B.eval (restartFourCoreRoot d q i)) ^ 2 / restartFourC ^ 2

/-- A comparison shape obtained by retaining the incoming polynomial jet
and shifting only the recovery root by its two-block shear. -/
def restartFourPureNormalShiftedShapeCurve
    (d : RestartFourAlgebraicData) (q a u : ℝ)
    (c₀ v : RestartFourPhaseCoefficientState) (s : ℝ) :
    RestartFourCoreWeight :=
  let c := c₀ + s • v
  let k := 2 * restartFourPureNormalRemainder d q a u / restartFourC
  let w := restartFourPhaseCoefficientChartToWeight d q c
  fun i ↦ w i *
    ((restartFourCoreRoot d q i - (a + k * s)) /
      (restartFourCoreRoot d q i - a))

/-- The common derivative of the actual return shape and the shifted-root
comparison shape. -/
def restartFourPureNormalReturnedWeightTangent
    (d : RestartFourAlgebraicData) (q a u : ℝ)
    (v : RestartFourPhaseCoefficientState) : RestartFourCoreWeight :=
  let z := (fderiv ℝ (restartFourPhaseCoefficientChartToWeight d q)
    (restartFourPhaseCoefficientBase a)) v
  let k := 2 * restartFourPureNormalRemainder d q a u / restartFourC
  fun i ↦ z i - k * restartFourWeightP d q a i /
    (restartFourCoreRoot d q i - a)

set_option maxHeartbeats 3000000 in
/-- The actual two-block multiplier shape and the pure recovery-root shift
have the same first derivative. -/
theorem hasDerivAt_restartFourPureNormal_shapes
    {d : RestartFourAlgebraicData} {q a u : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0)
    (hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    {v : RestartFourPhaseCoefficientState}
    (hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a)) v =
        (0, ![u, 0, 0, 0])) :
    HasDerivAt
        (restartFourPureNormalReturnShapeCurve d q
          (restartFourPhaseCoefficientBase a) v)
        (restartFourPureNormalReturnedWeightTangent d q a u v) 0 ∧
      HasDerivAt
        (restartFourPureNormalShiftedShapeCurve d q a u
          (restartFourPhaseCoefficientBase a) v)
        (restartFourPureNormalReturnedWeightTangent d q a u v) 0 := by
  let c₀ := restartFourPhaseCoefficientBase a
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  let weight := restartFourPhaseCoefficientChartToWeight d q
  let wcurve : ℝ → RestartFourCoreWeight := fun s ↦ weight (line s)
  let z : RestartFourCoreWeight := (fderiv ℝ weight c₀) v
  let bcoeff := restartFourPhasePartnerLowerCoefficients d q
  let db : Fin 4 → ℝ := (fderiv ℝ bcoeff c₀) v
  let pJet := restartFourLowerVariationPolynomial v.2
  let qJet := restartFourLowerVariationPolynomial db
  let rho := restartFourPureNormalRemainder d q a u
  let k := 2 * rho / restartFourC
  let returned : RestartFourCoreWeight := fun i ↦
    z i - k * restartFourWeightP d q a i /
      (restartFourCoreRoot d q i - a)
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor i
    rw [hp, zero_mul] at hprod
    exact hC hprod.symm
  have hraw : (∑ i : Fin 6,
      restartFourPhaseCoefficientRawWeight d q a restartFourP i) ≠ 0 := by
    have hn := (restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).1
    intro hz
    rw [restartFourPhaseCoefficientNormalizer, hz, inv_zero] at hn
    exact hC hn.symm
  have hweightAnalytic : AnalyticAt ℝ weight c₀ := by
    have hPevalBase (i : Fin 6) :
        (generalMonicPolynomial 4
            (restartFourPhaseCoefficientBase a).2).eval
          (restartFourCoreRoot d q i) ≠ 0 := by
      rw [restartFourPhaseCoefficientBase_polynomial]
      exact hPeval i
    have hrawBase :
        (∑ i : Fin 6,
          restartFourPhaseCoefficientRawWeight d q a
            (generalMonicPolynomial 4
              (restartFourPhaseCoefficientBase a).2) i) ≠ 0 := by
      rw [restartFourPhaseCoefficientBase_polynomial]
      exact hraw
    change AnalyticAt ℝ (restartFourPhaseCoefficientChartToWeight d q)
      (restartFourPhaseCoefficientBase a)
    exact restartFourPhaseCoefficientChartToWeight_analyticAt
      hcore hPevalBase hrawBase
  have hline₀ : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hwcurve : HasDerivAt wcurve z 0 := by
    change HasDerivAt (weight ∘ line) z 0
    simpa [z] using
      hweightAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hline₀.symm
  have hwcurve₀ : wcurve 0 = restartFourWeightP d q a := by
    rw [show wcurve 0 = weight c₀ by simp [wcurve, hline₀]]
    dsimp only [weight, c₀, restartFourPhaseCoefficientChartToWeight]
    rw [restartFourPhaseCoefficientBase_polynomial]
    change restartFourPhaseCoefficientWeight d q a restartFourP =
      restartFourWeightP d q a
    exact (restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).2
  have hsplitData := restartFourPhaseCoordinateMap_fderiv_pureNormal_split
    (d := d) (q := q) (a := a) (u := u)
      hfactor hcore hdetQ hv
  have hva : v.1 = 0 := hsplitData.1
  have hsplit : restartFourQ q * pJet + restartFourP * qJet =
      restartFourPureNormalQuotient d q a u := by
    simpa only [pJet, qJet, db, bcoeff, c₀] using hsplitData.2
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
  have hRcore (i : Fin 6) :
      (restartFourCoreRoot d q i - a) *
          (restartFourPureNormalQuotient d q a u).eval
            (restartFourCoreRoot d q i) = -rho := by
    have hdiv := congrArg
      (fun P : ℝ[X] ↦ P.eval (restartFourCoreRoot d q i))
      (restartFourPureNormal_division_identity d q a u)
    simp [eval_add, eval_mul, eval_sub, eval_X, eval_C,
      restartFourDelta_eval_coreRoot, rho] at hdiv
    linarith
  have hprod (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q i) *
        (restartFourQ q).eval (restartFourCoreRoot d q i) =
          restartFourC :=
    restartFour_coreRoot_product_eq_C hfactor i
  have hreturn : HasDerivAt
      (restartFourPureNormalReturnShapeCurve d q c₀ v) returned 0 := by
    apply hasDerivAt_pi.2
    intro i
    let xi := restartFourCoreRoot d q i
    have hwi : HasDerivAt (fun s ↦ wcurve s i) (z i) 0 := by
      have ht := hasFDerivAt_pi'.1 hwcurve.hasFDerivAt i
      simpa using ht.hasDerivAt
    have hAi := HasDerivAt.generalMonicPolynomial_four_eval hcoeffLine xi
    have hBi := HasDerivAt.generalMonicPolynomial_four_eval hbLine xi
    let ABcurve : ℝ → ℝ :=
      (fun s ↦ (generalMonicPolynomial 4 (line s).2).eval xi) *
        fun s ↦ (generalMonicPolynomial 4 (bcoeff (line s))).eval xi
    have hABraw := hAi.mul hBi
    change HasDerivAt ABcurve _ 0 at hABraw
    rw [hA₀, hB₀] at hABraw
    have hsplitEval := congrArg (fun P : ℝ[X] ↦ P.eval xi) hsplit
    simp only [eval_add, eval_mul] at hsplitEval
    have hAB : HasDerivAt ABcurve
        ((restartFourPureNormalQuotient d q a u).eval xi) 0 := by
      apply hABraw.congr_deriv
      simpa [pJet, qJet, mul_comm] using hsplitEval
    have hABzero : ABcurve 0 = restartFourC := by
      change (generalMonicPolynomial 4 (line 0).2).eval xi *
        (generalMonicPolynomial 4 (bcoeff (line 0))).eval xi = restartFourC
      rw [hA₀, hB₀]
      exact hprod i
    have hshape := (hwi.mul (hAB.pow 2)).div_const (restartFourC ^ 2)
    change HasDerivAt
      (fun s ↦ restartFourPureNormalReturnShapeCurve d q c₀ v s i)
      _ 0 at hshape
    have hshape' : HasDerivAt
        (fun s ↦ restartFourPureNormalReturnShapeCurve d q c₀ v s i)
        ((z i * restartFourC ^ 2 +
            restartFourWeightP d q a i *
              (2 * restartFourC *
                (restartFourPureNormalQuotient d q a u).eval xi)) /
          restartFourC ^ 2) 0 := by
      apply hshape.congr_deriv
      change (z i * ABcurve 0 ^ 2 +
          wcurve 0 i *
            (2 * ABcurve 0 ^ (2 - 1) *
              (restartFourPureNormalQuotient d q a u).eval xi)) /
          restartFourC ^ 2 = _
      rw [hABzero, hwcurve₀]
      norm_num
    apply hshape'.congr_deriv
    change ((z i * restartFourC ^ 2 +
          restartFourWeightP d q a i *
            (2 * restartFourC *
              (restartFourPureNormalQuotient d q a u).eval xi)) /
        restartFourC ^ 2) = returned i
    dsimp only [returned, k, xi]
    have hne : xi - a ≠ 0 := sub_ne_zero.mpr (hroot_ne i)
    have hR := hRcore i
    have hRdiv :
        (restartFourPureNormalQuotient d q a u).eval xi =
          -rho / (xi - a) := by
      apply (eq_div_iff hne).2
      linarith
    have hkR :
        2 * restartFourC *
              (restartFourPureNormalQuotient d q a u).eval xi /
            restartFourC ^ 2 =
          -k / (xi - a) := by
      rw [hRdiv]
      dsimp only [k]
      field_simp [hC, hne]
    calc
      (z i * restartFourC ^ 2 +
            restartFourWeightP d q a i *
              (2 * restartFourC *
                (restartFourPureNormalQuotient d q a u).eval xi)) /
          restartFourC ^ 2 =
          z i + restartFourWeightP d q a i *
            (2 * restartFourC *
                (restartFourPureNormalQuotient d q a u).eval xi /
          restartFourC ^ 2) := by
            field_simp [hC]
      _ = z i + restartFourWeightP d q a i *
          (-k / (xi - a)) := by rw [hkR]
      _ = z i - k * restartFourWeightP d q a i / (xi - a) := by ring
  have hshift : HasDerivAt
      (restartFourPureNormalShiftedShapeCurve d q a u c₀ v)
      returned 0 := by
    apply hasDerivAt_pi.2
    intro i
    let xi := restartFourCoreRoot d q i
    have hwi : HasDerivAt (fun s ↦ wcurve s i) (z i) 0 := by
      have ht := hasFDerivAt_pi'.1 hwcurve.hasFDerivAt i
      simpa using ht.hasDerivAt
    have hne : xi - a ≠ 0 := sub_ne_zero.mpr (hroot_ne i)
    have hnumRaw :=
      ((hasDerivAt_const_mul (x := (0 : ℝ)) k).add_const a).const_sub xi
    have hnumEq :
        (fun s : ℝ ↦ xi - (a + k * s)) =ᶠ[nhds 0]
          (fun s : ℝ ↦ xi - (k * s + a)) := by
      filter_upwards with s
      ring
    have hnum := hnumRaw.congr_of_eventuallyEq hnumEq
    have hratio := hnum.div_const (xi - a)
    have hmul := hwi.mul hratio
    change HasDerivAt
      (fun s ↦
        restartFourPureNormalShiftedShapeCurve d q a u c₀ v s i)
      _ 0 at hmul
    have hmul' : HasDerivAt
        (fun s ↦
          restartFourPureNormalShiftedShapeCurve d q a u c₀ v s i)
        (z i - k * restartFourWeightP d q a i / (xi - a)) 0 := by
      apply hmul.congr_deriv
      rw [hwcurve₀]
      field_simp [hne]
      ring
    simpa only [returned, xi] using hmul'
  refine ⟨?_, ?_⟩
  · simpa only [c₀, returned,
      restartFourPureNormalReturnedWeightTangent, z, k, rho] using hreturn
  · simpa only [c₀, returned,
      restartFourPureNormalReturnedWeightTangent, z, k, rho] using hshift

end

end ProofProject
