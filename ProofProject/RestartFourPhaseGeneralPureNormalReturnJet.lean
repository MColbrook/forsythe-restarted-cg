module

public import ProofProject.RestartFourPhaseGeneralPureNormalSplit
public import ProofProject.RestartFourPureNormalReturnedCoefficientJet

@[expose] public section


/-!
# The pure-normal two-block jet at an arbitrary fixed-sheet phase

The distinguished `P,Q` calculation is not enough for the mixed Taylor
column: that column differentiates the normal derivative while the three
fixed-sheet coordinates move.  This file repeats the normalization argument
at an arbitrary regular zero-normal coefficient state.  Its only algebraic
input is the base-independent differentiated factor identity from
`RestartFourPhaseGeneralPureNormalSplit`.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

local notation "RestartFourCoreWeight" => (Fin 6 → ℝ)

/-- The fixed-sheet factor scalar at an arbitrary coefficient state. -/
def restartFourGeneralFactorC
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c : RestartFourPhaseCoefficientState) : ℝ :=
  restartFourPhaseFactorC d q c.1
    (generalMonicPolynomial 4 c.2)
    (restartFourPhaseCoefficientPartner d q c)

/-- The two-block multiplier shape, divided by its fixed-sheet scalar. -/
def restartFourGeneralPureNormalReturnShapeCurve
    (d : RestartFourAlgebraicData) (q : ℝ)
    (c₀ v : RestartFourPhaseCoefficientState) (s : ℝ) :
    RestartFourCoreWeight :=
  let c := c₀ + s • v
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhaseCoefficientPartner d q c
  let w := restartFourPhaseCoefficientChartToWeight d q c
  let C₀ := restartFourGeneralFactorC d q c₀
  fun i ↦ w i * (A.eval (restartFourCoreRoot d q i) *
    B.eval (restartFourCoreRoot d q i)) ^ 2 / C₀ ^ 2

/-- Comparison shape obtained by shifting only the recovery root by the
two-block shear supplied by the arbitrary fixed-sheet factor scalar. -/
def restartFourGeneralPureNormalShiftedShapeCurve
    (d : RestartFourAlgebraicData) (q u : ℝ)
    (c₀ v : RestartFourPhaseCoefficientState) (s : ℝ) :
    RestartFourCoreWeight :=
  let c := c₀ + s • v
  let C₀ := restartFourGeneralFactorC d q c₀
  let k := 2 * (restartFourDelta d q).eval c₀.1 * u / C₀
  let w := restartFourPhaseCoefficientChartToWeight d q c
  fun i ↦ w i *
    ((restartFourCoreRoot d q i - (c₀.1 + k * s)) /
      (restartFourCoreRoot d q i - c₀.1))

/-- Common first variation of the normalized return and shifted-root
comparison shapes. -/
def restartFourGeneralPureNormalReturnedWeightTangent
    (d : RestartFourAlgebraicData) (q u : ℝ)
    (c₀ v : RestartFourPhaseCoefficientState) : RestartFourCoreWeight :=
  let w := restartFourPhaseCoefficientChartToWeight d q c₀
  let z := (fderiv ℝ (restartFourPhaseCoefficientChartToWeight d q) c₀) v
  let C₀ := restartFourGeneralFactorC d q c₀
  let k := 2 * (restartFourDelta d q).eval c₀.1 * u / C₀
  fun i ↦ z i - k * w i /
    (restartFourCoreRoot d q i - c₀.1)

/-- On a regular zero-normal phase, the incoming and partner polynomial
values multiply to the factor scalar at every core root. -/
theorem restartFourGeneral_fixedSheet_product_at_coreRoot
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hregular : RestartFourPhaseZeroNormalTwoStepRegular d q c)
    (hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ c.1)
    (i : Fin 6) :
    (generalMonicPolynomial 4 c.2).eval (restartFourCoreRoot d q i) *
        (restartFourPhaseCoefficientPartner d q c).eval
          (restartFourCoreRoot d q i) =
      restartFourGeneralFactorC d q c := by
  let A := generalMonicPolynomial 4 c.2
  let B := restartFourPhaseCoefficientPartner d q c
  let C₀ := restartFourGeneralFactorC d q c
  let xi := restartFourCoreRoot d q i
  have hnext : (restartFourPhaseSuccessorState d q c).1 = c.1 :=
    restartFourPhaseSuccessorState_fst_eq_of_factorU_zero
      hregular.first.core_injective hregular.first.incoming_eval_ne
      hregular.first.partner_raw_det_ne hregular.first.factorC_ne
      hregular.normal_zero
  have hmom := restartFourPhasePartner_factor_moments
    (d := d) (q := q) (a := c.1) (A := A)
      (by simpa only [A] using hregular.first.incoming_eval_ne)
      (by simpa only [A, B, restartFourPhaseCoefficientPartner] using
        hregular.first.partner_raw_det_ne)
  have hid := restartFourPhaseFactor_coordinate_identity
    (d := d) (q := q) (a := c.1) (A := A) (B := B)
      hregular.first.core_injective hmom
      (by simpa only [C₀, B, A, restartFourGeneralFactorC,
        restartFourPhaseCoefficientPartner] using hregular.first.factorC_ne)
  have heval := congrArg (fun P : ℝ[X] ↦ P.eval xi) hid
  have hdelta : (restartFourDelta d q).eval xi = 0 := by
    simpa only [xi] using restartFourDelta_eval_coreRoot d q i
  have hnext' : restartFourPhaseNextRecoveryRoot d q c.1 A B = c.1 := by
    simpa only [restartFourPhaseSuccessorState, A, B,
      restartFourPhaseCoefficientPartner] using hnext
  have hne : xi - c.1 ≠ 0 := sub_ne_zero.mpr (hroot_ne i)
  simp only [restartFourPhaseFactorProduct, eval_mul, eval_add, eval_sub,
    eval_X, eval_C, hdelta, zero_mul, zero_add, hnext', A, B, C₀,
    restartFourGeneralFactorC] at heval
  change (generalMonicPolynomial 4 c.2).eval xi *
        (restartFourPhaseCoefficientPartner d q c).eval xi =
      restartFourPhaseFactorC d q c.1
        (generalMonicPolynomial 4 c.2)
        (restartFourPhaseCoefficientPartner d q c)
  have hmul : (xi - c.1) *
      ((generalMonicPolynomial 4 c.2).eval xi *
        (restartFourPhaseCoefficientPartner d q c).eval xi) =
      (xi - c.1) *
        restartFourPhaseFactorC d q c.1
          (generalMonicPolynomial 4 c.2)
          (restartFourPhaseCoefficientPartner d q c) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using heval
  exact ((mul_eq_mul_left_iff).mp hmul).resolve_right hne

set_option maxHeartbeats 6000000 in
/-- At an arbitrary regular zero-normal phase, the actual two-block
multiplier shape and the shifted-root comparison have the same first jet. -/
theorem hasDerivAt_restartFourGeneralPureNormal_shapes
    {d : RestartFourAlgebraicData} {q u : ℝ}
    {c₀ v : RestartFourPhaseCoefficientState}
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hregular : RestartFourPhaseZeroNormalTwoStepRegular d q c₀)
    (hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ c₀.1)
    (hv : (fderiv ℝ (restartFourPhaseCoordinateMap d q) c₀) v =
      (0, ![u, 0, 0, 0])) :
    HasDerivAt
        (restartFourGeneralPureNormalReturnShapeCurve d q c₀ v)
        (restartFourGeneralPureNormalReturnedWeightTangent d q u c₀ v) 0 ∧
      HasDerivAt
        (restartFourGeneralPureNormalShiftedShapeCurve d q u c₀ v)
        (restartFourGeneralPureNormalReturnedWeightTangent d q u c₀ v) 0 := by
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  let weight := restartFourPhaseCoefficientChartToWeight d q
  let w₀ : RestartFourCoreWeight := weight c₀
  let wcurve : ℝ → RestartFourCoreWeight := fun s ↦ weight (line s)
  let z : RestartFourCoreWeight := (fderiv ℝ weight c₀) v
  let bcoeff := restartFourPhasePartnerLowerCoefficients d q
  let db : Fin 4 → ℝ := (fderiv ℝ bcoeff c₀) v
  let pJet := restartFourLowerVariationPolynomial v.2
  let qJet := restartFourLowerVariationPolynomial db
  let A := generalMonicPolynomial 4 c₀.2
  let B := restartFourPhaseCoefficientPartner d q c₀
  let C₀ := restartFourGeneralFactorC d q c₀
  let rho := (restartFourDelta d q).eval c₀.1 * u
  let k := 2 * rho / C₀
  let returned : RestartFourCoreWeight := fun i ↦
    z i - k * w₀ i / (restartFourCoreRoot d q i - c₀.1)
  have hC : C₀ ≠ 0 := by
    simpa only [C₀, A, B, restartFourGeneralFactorC,
      restartFourPhaseCoefficientPartner] using hregular.first.factorC_ne
  have hweightAnalytic : AnalyticAt ℝ weight c₀ := by
    exact restartFourPhaseCoefficientChartToWeight_analyticAt
      hregular.first.core_injective hregular.first.incoming_eval_ne
      hregular.first.incoming_raw_sum_ne
  have hline₀ : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hwcurve : HasDerivAt wcurve z 0 := by
    change HasDerivAt (weight ∘ line) z 0
    simpa [z] using
      hweightAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hline₀.symm
  have hwcurve₀ : wcurve 0 = w₀ := by simp [wcurve, hline₀, w₀]
  have hva : v.1 = 0 :=
    (restartFourPhaseCoordinateMap_fderiv_pureNormal_factorIdentity_general
      hroot hregular.first.core_injective hregular.first hv).1
  have hfactor :=
    (restartFourPhaseCoordinateMap_fderiv_pureNormal_factorIdentity_general
      hroot hregular.first.core_injective hregular.first hv).2
  have hrootLine (s : ℝ) : (line s).1 = c₀.1 := by
    simp [line, hva]
  have hcoeffLine : HasDerivAt (fun s ↦ (line s).2) v.2 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).mul_const (v.2 j)).const_add
        (c₀.2 j)
  have hbAnalytic : AnalyticAt ℝ bcoeff c₀ := by
    simpa only [bcoeff] using
      restartFourPhasePartnerLowerCoefficients_analyticAt_of_stepRegular
        hroot hregular.first
  have hbLineRaw :=
    hbAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hline₀.symm
  have hbLine : HasDerivAt (fun s ↦ bcoeff (line s)) db 0 := by
    change HasDerivAt (bcoeff ∘ line) db 0
    simpa only [db] using hbLineRaw
  have hA₀ : generalMonicPolynomial 4 (line 0).2 = A := by rw [hline₀]
  have hB₀ : generalMonicPolynomial 4 (bcoeff (line 0)) = B := by
    rw [hline₀]
    exact (restartFourPhaseCoefficientPartner_eq_generalMonicPolynomial
      d q c₀).symm
  have hreturn : HasDerivAt
      (restartFourGeneralPureNormalReturnShapeCurve d q c₀ v)
      returned 0 := by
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
    have hfactorXi := hfactor xi
    have hdelta : (restartFourDelta d q).eval xi = 0 := by
      simpa only [xi] using restartFourDelta_eval_coreRoot d q i
    have hne : xi - c₀.1 ≠ 0 := sub_ne_zero.mpr (hroot_ne i)
    have hjet : pJet.eval xi * B.eval xi + A.eval xi * qJet.eval xi =
        -rho / (xi - c₀.1) := by
      have ht : (xi - c₀.1) *
          (pJet.eval xi * B.eval xi + A.eval xi * qJet.eval xi) = -rho := by
        simpa only [pJet, qJet, db, bcoeff, A, B, rho, hdelta,
          zero_mul, zero_sub] using hfactorXi
      apply (eq_div_iff hne).2
      linarith
    have hAB : HasDerivAt ABcurve (-rho / (xi - c₀.1)) 0 := by
      apply hABraw.congr_deriv
      simpa only [pJet, qJet, db] using hjet
    have hABzero : ABcurve 0 = C₀ := by
      change (generalMonicPolynomial 4 (line 0).2).eval xi *
        (generalMonicPolynomial 4 (bcoeff (line 0))).eval xi = C₀
      rw [hA₀, hB₀]
      simpa only [A, B, C₀, xi] using
        restartFourGeneral_fixedSheet_product_at_coreRoot
          hregular hroot_ne i
    have hshape := (hwi.mul (hAB.pow 2)).div_const (C₀ ^ 2)
    change HasDerivAt
      (fun s ↦ restartFourGeneralPureNormalReturnShapeCurve
        d q c₀ v s i) _ 0 at hshape
    have hshape' : HasDerivAt
        (fun s ↦ restartFourGeneralPureNormalReturnShapeCurve
          d q c₀ v s i)
        ((z i * C₀ ^ 2 + w₀ i *
            (2 * C₀ * (-rho / (xi - c₀.1)))) / C₀ ^ 2) 0 := by
      apply hshape.congr_deriv
      change (z i * ABcurve 0 ^ 2 +
          wcurve 0 i * (2 * ABcurve 0 ^ (2 - 1) *
            (-rho / (xi - c₀.1)))) / C₀ ^ 2 = _
      rw [hABzero, hwcurve₀]
      norm_num
    apply hshape'.congr_deriv
    change ((z i * C₀ ^ 2 + w₀ i *
          (2 * C₀ * (-rho / (xi - c₀.1)))) / C₀ ^ 2) =
      z i - k * w₀ i / (xi - c₀.1)
    dsimp only [k]
    field_simp [hC, hne]
    ring
  have hshift : HasDerivAt
      (restartFourGeneralPureNormalShiftedShapeCurve d q u c₀ v)
      returned 0 := by
    apply hasDerivAt_pi.2
    intro i
    let xi := restartFourCoreRoot d q i
    have hwi : HasDerivAt (fun s ↦ wcurve s i) (z i) 0 := by
      have ht := hasFDerivAt_pi'.1 hwcurve.hasFDerivAt i
      simpa using ht.hasDerivAt
    have hne : xi - c₀.1 ≠ 0 := sub_ne_zero.mpr (hroot_ne i)
    have hnumRaw :=
      ((hasDerivAt_const_mul (x := (0 : ℝ)) k).add_const c₀.1).const_sub xi
    have hnumEq :
        (fun s : ℝ ↦ xi - (c₀.1 + k * s)) =ᶠ[nhds 0]
          (fun s : ℝ ↦ xi - (k * s + c₀.1)) := by
      filter_upwards with s
      ring
    have hnum := hnumRaw.congr_of_eventuallyEq hnumEq
    have hratio := hnum.div_const (xi - c₀.1)
    have hmul := hwi.mul hratio
    have hmulGeneral : HasDerivAt
        (fun s ↦ restartFourGeneralPureNormalShiftedShapeCurve
          d q u c₀ v s i)
        (z i * ((xi - (c₀.1 + k * 0)) / (xi - c₀.1)) +
          wcurve 0 i * (-k / (xi - c₀.1))) 0 := by
      apply hmul.congr_of_eventuallyEq
      filter_upwards with s
      simp only [restartFourGeneralPureNormalShiftedShapeCurve,
        wcurve, weight, line, C₀, k, rho]
      simp only [Pi.mul_apply]
      ring
    have hmul' : HasDerivAt
        (fun s ↦ restartFourGeneralPureNormalShiftedShapeCurve
          d q u c₀ v s i)
        (z i - k * w₀ i / (xi - c₀.1)) 0 := by
      apply hmulGeneral.congr_deriv
      rw [hwcurve₀]
      field_simp [hne]
      ring
    simpa only [returned, xi] using hmul'
  refine ⟨?_, ?_⟩
  · apply hreturn.congr_deriv
    funext i
    simp only [returned, restartFourGeneralPureNormalReturnedWeightTangent,
      w₀, z, C₀, k, rho]
    ring
  · apply hshift.congr_deriv
    funext i
    simp only [returned, restartFourGeneralPureNormalReturnedWeightTangent,
      w₀, z, C₀, k, rho]
    ring

/-- The two comparison shapes both start at the incoming normalized weight. -/
theorem restartFourGeneralPureNormal_shapes_zero
    {d : RestartFourAlgebraicData} {q u : ℝ}
    {c₀ v : RestartFourPhaseCoefficientState}
    (hregular : RestartFourPhaseZeroNormalTwoStepRegular d q c₀)
    (hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ c₀.1) :
    restartFourGeneralPureNormalReturnShapeCurve d q c₀ v 0 =
        restartFourPhaseCoefficientChartToWeight d q c₀ ∧
      restartFourGeneralPureNormalShiftedShapeCurve d q u c₀ v 0 =
        restartFourPhaseCoefficientChartToWeight d q c₀ := by
  let C₀ := restartFourGeneralFactorC d q c₀
  have hC : C₀ ≠ 0 := by
    simpa only [C₀, restartFourGeneralFactorC,
      restartFourPhaseCoefficientPartner] using hregular.first.factorC_ne
  constructor
  · funext i
    have hprod := restartFourGeneral_fixedSheet_product_at_coreRoot
      hregular hroot_ne i
    simp only [restartFourGeneralPureNormalReturnShapeCurve, zero_smul,
      add_zero]
    rw [hprod]
    field_simp [C₀, hC]
  · funext i
    have hne : restartFourCoreRoot d q i - c₀.1 ≠ 0 :=
      sub_ne_zero.mpr (hroot_ne i)
    simp only [restartFourGeneralPureNormalShiftedShapeCurve, zero_smul,
      add_zero, mul_zero]
    field_simp [hne]

set_option maxHeartbeats 8000000 in
/-- Pure intrinsic-normal coefficient return at an arbitrary nearby
zero-normal phase.  The polynomial coefficients return exactly; only the
recovery root acquires the harmless two-block shear. -/
theorem hasDerivAt_restartFourGeneralPureNormal_twoSuccessorState
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q u : ℝ} {c₀ v : RestartFourPhaseCoefficientState}
    (hroot : ∀ i : Fin 6,
      AnalyticAt ℝ (fun q' ↦ restartFourCoreRoot d q' i) q)
    (hroot_ne : ∀ i : Fin 6,
      restartFourCoreRoot d q i ≠ c₀.1)
    (hopen : ∀ᶠ qc in nhds (q, c₀),
      RestartFourPhaseOpenTripleData d qc)
    (hzero : (restartFourPhaseCoordinateMap d q c₀).2 0 = 0)
    (hv : (fderiv ℝ
      (restartFourPhaseCoordinateMap d q) c₀) v =
        (0, ![u, 0, 0, 0])) :
    let C₀ := restartFourGeneralFactorC d q c₀
    let k := 2 * (restartFourDelta d q).eval c₀.1 * u / C₀
    HasDerivAt
      (fun s : ℝ ↦
        restartFourPhaseSuccessorState d q
          (restartFourPhaseSuccessorState d q (c₀ + s • v)))
      (k, v.2) 0 := by
  dsimp only
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  let weight := restartFourPhaseCoefficientChartToWeight d q
  let w₀ : RestartFourCoreWeight := weight c₀
  let returnWeight : ℝ → RestartFourCoreWeight := fun s ↦
    generalSquaredWeightMap 4 (restartFourCoreRoot d q)
      (generalSquaredWeightMap 4 (restartFourCoreRoot d q)
        (weight (line s)))
  let C₀ := restartFourGeneralFactorC d q c₀
  let k := 2 * (restartFourDelta d q).eval c₀.1 * u / C₀
  let targetCoeff : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    (c₀.1 + k * s, (line s).2)
  let targetWeight : ℝ → RestartFourCoreWeight := fun s ↦
    weight (targetCoeff s)
  let returnShape := restartFourGeneralPureNormalReturnShapeCurve d q c₀ v
  let shiftedShape :=
    restartFourGeneralPureNormalShiftedShapeCurve d q u c₀ v
  let returned :=
    restartFourGeneralPureNormalReturnedWeightTangent d q u c₀ v
  let normalizeCurve (W : ℝ → RestartFourCoreWeight) :
      ℝ → RestartFourCoreWeight := fun s i ↦ W s i / ∑ j, W s j
  let normalizedTangent : RestartFourCoreWeight := fun i ↦
    returned i - w₀ i * ∑ j, returned j
  have htriple := hopen.self_of_nhds
  have hfixed : RestartFourPhaseFixedSheetRegularData d (q, c₀) := by
    exact restartFourPhaseFixedSheetRegularData_of_openNonzero
      hd htriple.parameter_mem htriple.first htriple.second
        htriple.returned hzero
  have hline₀ : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hjointLine : Tendsto (fun s ↦ (q, line s)) (nhds 0)
      (nhds (q, c₀)) := by
    simpa only [hline₀] using
      (continuousAt_const.prodMk hline.continuousAt).tendsto
  have eregular : ∀ᶠ s in nhds (0 : ℝ),
      RestartFourPhaseOpenTripleData d (q, line s) :=
    hjointLine.eventually hopen
  have hshapes := hasDerivAt_restartFourGeneralPureNormal_shapes
    hroot hfixed.regular hroot_ne hv
  have hva : v.1 = 0 :=
    (restartFourPhaseCoordinateMap_fderiv_pureNormal_factorIdentity_general
      hroot hfixed.regular.first.core_injective hfixed.regular.first
        hv).1
  have hrootLine (s : ℝ) : (line s).1 = c₀.1 := by
    simp [line, hva]
  have hshapeZero := restartFourGeneralPureNormal_shapes_zero
    (u := u) (v := v) hfixed.regular hroot_ne
  have hsum₀ : ∑ i : Fin 6, w₀ i = 1 := by
    simpa only [w₀, weight, restartFourPhaseCoefficientChartToWeight]
      using restartFourPhaseCoefficientWeight_sum_eq_one
        hfixed.regular.first.incoming_raw_sum_ne
  have hreturnNormalized :
      HasDerivAt (normalizeCurve returnShape) normalizedTangent 0 := by
    simpa only [normalizeCurve, returnShape, returned, normalizedTangent,
      w₀] using
        HasDerivAt.normalizeFiniteWeight hshapes.1 hshapeZero.1 hsum₀
  have hshiftNormalized :
      HasDerivAt (normalizeCurve shiftedShape) normalizedTangent 0 := by
    simpa only [normalizeCurve, shiftedShape, returned, normalizedTangent,
      w₀] using
        HasDerivAt.normalizeFiniteWeight hshapes.2 hshapeZero.2 hsum₀
  have ereturn : returnWeight =ᶠ[nhds 0] normalizeCurve returnShape := by
    filter_upwards [eregular] with s hs
    have hreg := hs.twoStepRegular hd
    have hraw := hreg.squaredWeightReturn_eq_normalized_phaseShape
    let rawShape : RestartFourCoreWeight := fun i ↦
      weight (line s) i *
        ((generalMonicPolynomial 4 (line s).2).eval
            (restartFourCoreRoot d q i) *
          (restartFourPhaseCoefficientPartner d q (line s)).eval
            (restartFourCoreRoot d q i)) ^ 2
    have hRestartC : restartFourC ^ 2 ≠ 0 := by
      exact pow_ne_zero _ (by norm_num [restartFourC])
    have hC : C₀ ^ 2 ≠ 0 := by
      exact pow_ne_zero _ (by
        simpa only [C₀, restartFourGeneralFactorC,
          restartFourPhaseCoefficientPartner] using
            hfixed.regular.first.factorC_ne)
    have hscaleRestart := normalizeFiniteRestriction_commonScale rawShape
      (c := (restartFourC ^ 2)⁻¹) (inv_ne_zero hRestartC)
    have hscaleCurrent := normalizeFiniteRestriction_commonScale rawShape
      (c := (C₀ ^ 2)⁻¹) (inv_ne_zero hC)
    have hactual : returnWeight s =
        fun i ↦ ((restartFourC ^ 2)⁻¹ * rawShape i) /
          ∑ j, (restartFourC ^ 2)⁻¹ * rawShape j := by
      simpa only [returnWeight, rawShape, weight, line,
        restartFourPhaseCoefficientPartner, div_eq_inv_mul, mul_comm]
        using hraw
    rw [hactual, hscaleRestart]
    rw [← hscaleCurrent]
    funext i
    simp only [normalizeCurve, returnShape,
      restartFourGeneralPureNormalReturnShapeCurve, rawShape,
      div_eq_inv_mul]
    ring
  have hreturnWeight : HasDerivAt returnWeight normalizedTangent 0 :=
    hreturnNormalized.congr_of_eventuallyEq ereturn
  have eshift : targetWeight =ᶠ[nhds 0] normalizeCurve shiftedShape := by
    filter_upwards [eregular] with s hs
    have hrawLine : (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q c₀.1
          (generalMonicPolynomial 4 (line s).2) i) ≠ 0 := by
      simpa only [restartFourPhaseIncomingRawSum, hrootLine s] using
        hs.first.incomingRawSum
    have ht := restartFourPureNormal_normalizedShiftedShape_eq_weight
      (d := d) (q := q) (a := c₀.1) (a' := c₀.1 + k * s)
      (c := line s) (hcroot := hrootLine s)
      (hraw := hrawLine) (hroot_ne := hroot_ne)
    symm
    simpa only [targetWeight, targetCoeff, weight, normalizeCurve,
      shiftedShape, restartFourGeneralPureNormalShiftedShapeCurve, k, C₀]
      using ht
  have htargetWeight : HasDerivAt targetWeight normalizedTangent 0 :=
    hshiftNormalized.congr_of_eventuallyEq eshift
  have hreturnWeightZero : returnWeight 0 = w₀ := by
    rw [ereturn.self_of_nhds]
    change (fun i ↦ returnShape 0 i / ∑ j, returnShape 0 j) = w₀
    rw [show returnShape 0 = w₀ by
      simpa only [returnShape, w₀, weight] using hshapeZero.1, hsum₀]
    funext i
    simp
  have htargetWeightZero : targetWeight 0 = w₀ := by
    rw [eshift.self_of_nhds]
    change (fun i ↦ shiftedShape 0 i / ∑ j, shiftedShape 0 j) = w₀
    rw [show shiftedShape 0 = w₀ by
      simpa only [shiftedShape, w₀, weight] using hshapeZero.2, hsum₀]
    funext i
    simp
  have hnormalizer : restartFourPhaseCoefficientNormalizer d q c₀.1
      (generalMonicPolynomial 4 c₀.2) ≠ 0 := by
    rw [restartFourPhaseCoefficientNormalizer]
    exact inv_ne_zero hfixed.regular.first.incoming_raw_sum_ne
  have hscale : degreeFourRecoveredScale (restartFourCoreRoot d q) w₀ ≠ 0 := by
    rw [show w₀ = restartFourPhaseCoefficientWeight d q c₀.1
        (generalMonicPolynomial 4 c₀.2) by rfl,
      restartFourPhaseCoefficientWeight_recoveredScale
        hfixed.regular.first.core_injective
        (generalMonicPolynomial_isMonicOfDegree (by norm_num) c₀.2)
        hfixed.regular.first.incoming_eval_ne
        hfixed.regular.first.incoming_weight_det_ne]
    exact hnormalizer
  let decoder := restartFourPhaseWeightToCoefficientChart d q
  have hdecoder : AnalyticAt ℝ decoder w₀ := by
    simpa only [decoder] using restartFourPhaseWeightToCoefficientChart_analyticAt
      hfixed.regular.first.incoming_weight_det_ne hscale
  let decodedTangent := (fderiv ℝ decoder w₀) normalizedTangent
  have hdecodedReturn : HasDerivAt (decoder ∘ returnWeight)
      decodedTangent 0 :=
    hdecoder.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hreturnWeight hreturnWeightZero.symm
  have hdecodedTarget : HasDerivAt (decoder ∘ targetWeight)
      decodedTangent 0 :=
    hdecoder.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 htargetWeight htargetWeightZero.symm
  let returnCoeff : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    restartFourPhaseSuccessorState d q
      (restartFourPhaseSuccessorState d q (line s))
  have ereturnDecoded : returnCoeff =ᶠ[nhds 0]
      (decoder ∘ returnWeight) := by
    filter_upwards [eregular] with s hs
    have hreg := hs.twoStepRegular hd
    have hreturnChart := hreg.squaredWeightReturn
    change returnCoeff s = decoder (returnWeight s)
    rw [show returnWeight s = weight (returnCoeff s) by
      simpa only [returnWeight, returnCoeff, weight, line] using
        hreturnChart]
    symm
    exact restartFourPhaseWeightToCoefficientChart_toWeight
      hreg.first.core_injective hreg.returned_eval_ne
        hreg.returned_raw_sum_ne hreg.returned_weight_det_ne
  have htargetLine : HasDerivAt targetCoeff (k, v.2) 0 := by
    have hfirst := (hasDerivAt_const_mul (x := (0 : ℝ)) k).add_const c₀.1
    have hfirst' : HasDerivAt (fun s : ℝ ↦ c₀.1 + k * s) k 0 := by
      simpa only [add_comm] using hfirst
    have hsecond : HasDerivAt (fun s ↦ (line s).2) v.2 0 := by
      exact (hasFDerivAt_snd (p := line 0)).comp_hasDerivAt 0 hline
    simpa only [targetCoeff] using hfirst'.prodMk hsecond
  have hjointTarget : Tendsto (fun s ↦ (q, targetCoeff s)) (nhds 0)
      (nhds (q, c₀)) := by
    have hqconst : ContinuousAt (fun _ : ℝ ↦ q) 0 := continuousAt_const
    have ht := (hqconst.prodMk htargetLine.continuousAt).tendsto
    have htargetZero : targetCoeff 0 = c₀ := by
      apply Prod.ext
      · simp [targetCoeff]
      · simp [targetCoeff, hline₀]
    simpa only [htargetZero] using ht
  have eregularTarget : ∀ᶠ s in nhds (0 : ℝ),
      RestartFourPhaseOpenTripleData d (q, targetCoeff s) :=
    hjointTarget.eventually hopen
  have etargetDecoded : targetCoeff =ᶠ[nhds 0]
      (decoder ∘ targetWeight) := by
    filter_upwards [eregularTarget] with s hs
    change targetCoeff s = decoder (weight (targetCoeff s))
    symm
    exact restartFourPhaseWeightToCoefficientChart_toWeight
      (restartFourCoreRoot_injective_of_certificate hd hs.parameter_mem)
      (by simpa [restartFourPhaseIncomingEval] using hs.first.incomingEval)
      (by simpa [restartFourPhaseIncomingRawSum] using hs.first.incomingRawSum)
      (by simpa [restartFourPhaseIncomingWeightDet, weight] using
        hs.first.incomingWeightDet)
  have hreturnCoeff : HasDerivAt returnCoeff decodedTangent 0 :=
    hdecodedReturn.congr_of_eventuallyEq ereturnDecoded
  have htargetDecoded : HasDerivAt targetCoeff decodedTangent 0 :=
    hdecodedTarget.congr_of_eventuallyEq etargetDecoded
  have hresult : HasDerivAt returnCoeff (k, v.2) 0 :=
    hreturnCoeff.congr_deriv (htargetDecoded.unique htargetLine)
  simpa only [returnCoeff, line, k, C₀] using hresult

end

end ProofProject
