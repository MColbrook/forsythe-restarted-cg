module

public import ProofProject.TwoRestartGeneralPureNormalReturnShape

@[expose] public section


/-!
# Decoded arbitrary-restart pure-normal return column

This module transports the degree-uniform multiplier-shape calculation
through the nonlinear coefficient decoder. The result is the
two-successor coefficient jet at an arbitrary regular zero-normal
phase. It is the replacement for the restart-four-only
normal-column calculation.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

local notation "CoreWeight" => (fun r : ℕ ↦ (Fin (r + 2) → ℝ))

private theorem hasDerivAt_normalizeFiniteWeight
    {J : Type*} [Fintype J]
    {W : ℝ → J → ℝ} {w y : J → ℝ}
    (hW : HasDerivAt W y 0) (hWzero : W 0 = w)
    (hwsum : ∑ i, w i = 1) :
    HasDerivAt
      (fun t i ↦ W t i / ∑ j, W t j)
      (fun i ↦ y i - w i * ∑ j, y j) 0 := by
  have hcoord (i : J) : HasDerivAt (fun t ↦ W t i) (y i) 0 := by
    have hi := hasFDerivAt_pi'.1 hW.hasFDerivAt i
    simpa using hi.hasDerivAt
  have hsum : HasDerivAt (fun t ↦ ∑ j, W t j) (∑ j, y j) 0 := by
    have h := HasDerivAt.sum (u := (Finset.univ : Finset J))
      (fun j _ ↦ hcoord j)
    convert h using 1 <;> try rfl
    funext t
    simp
  have hsumzero : (∑ j, W 0 j) = 1 := by rw [hWzero, hwsum]
  apply hasDerivAt_pi.2
  intro i
  have hquot := (hcoord i).div hsum (by simpa [hsumzero])
  convert hquot using 1 <;> try rfl
  rw [hWzero, hwsum]
  ring

/-- The ordinary open algebraic conditions needed by two consecutive
monic squared-weight blocks in the nonlinear coefficient chart. -/
structure TwoRestartPhaseTwoStepRegularData
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (c : TwoRestartPhaseCoefficientState r) : Prop where
  parameter_mem : q ∈ source.parameterDomain
  incoming_eval_ne : ∀ i : Fin (r + 2),
    (generalMonicPolynomial r c.2).eval (source.germ.coreRoot q i) ≠ 0
  incoming_zero_ne : (generalMonicPolynomial r c.2).eval 0 ≠ 0
  incoming_raw_sum_ne : (∑ i : Fin (r + 2),
    twoRestartPhaseCoefficientRawWeight source q c.1
      (generalMonicPolynomial r c.2) i) ≠ 0
  incoming_weight_det_ne :
    (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientChartToWeight source q c)).det ≠ 0
  partner_raw_det_ne :
    (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePartnerRawWeight source q c.1
        (generalMonicPolynomial r c.2))).det ≠ 0
  factorC_ne : twoRestartGeneralFactorC source q c ≠ 0
  partner_eval_ne : ∀ i : Fin (r + 2),
    (twoRestartPhasePartnerPolynomial source q c.1
      (generalMonicPolynomial r c.2)).eval (source.germ.coreRoot q i) ≠ 0
  partner_zero_ne :
    (twoRestartPhasePartnerPolynomial source q c.1
      (generalMonicPolynomial r c.2)).eval 0 ≠ 0
  successor_raw_sum_ne : (∑ i : Fin (r + 2),
    twoRestartPhaseCoefficientRawWeight source q
      (twoRestartPhaseSuccessorState source q c).1
      (generalMonicPolynomial r
        (twoRestartPhaseSuccessorState source q c).2) i) ≠ 0
  successor_weight_det_ne :
    (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientChartToWeight source q
        (twoRestartPhaseSuccessorState source q c))).det ≠ 0
  incoming_energy_ne : canonicalMonicEnergy r (source.germ.coreRoot q)
    (twoRestartPhaseCoefficientChartToWeight source q c) ≠ 0
  successor_energy_ne : canonicalMonicEnergy r (source.germ.coreRoot q)
    (twoRestartPhaseCoefficientChartToWeight source q
      (twoRestartPhaseSuccessorState source q c)) ≠ 0

/-- The normalized monic two-block return on coefficient-chart
weights. -/
def twoRestartPhaseMonicTwoBlockReturn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (c : TwoRestartPhaseCoefficientState r) : CoreWeight r :=
  generalMonicSquaredWeightMap r (source.germ.coreRoot q)
    (generalMonicSquaredWeightMap r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientChartToWeight source q c))

set_option maxHeartbeats 12000000 in
/-- Decode the two-block monic return along a pure-normal coefficient line.
The polynomial coefficients return to first order, while the recovery root
acquires precisely the shear. -/
theorem hasDerivAt_twoRestartGeneralPureNormal_decodedTwoBlockReturn
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q u : ℝ} {c₀ v : TwoRestartPhaseCoefficientState r}
    (hopen : ∀ᶠ c in nhds c₀,
      TwoRestartPhaseTwoStepRegularData source q c)
    (hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c₀.1
      (generalMonicPolynomial r c₀.2)
      (twoRestartPhasePartnerPolynomial source q c₀.1
        (generalMonicPolynomial r c₀.2)) = 0)
    (hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠ c₀.1)
    (hv : (fderiv ℝ (twoRestartPhaseCoordinateMap source q) c₀) v =
      twoRestartPureNormalFactorDirection u) :
    let C₀ := twoRestartGeneralFactorC source q c₀
    let k := 2 * (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u / C₀
    HasDerivAt
      (fun s : ℝ ↦ twoRestartPhaseWeightToCoefficientChart source q
        (twoRestartPhaseMonicTwoBlockReturn source q (c₀ + s • v)))
      (k, v.2) 0 := by
  dsimp only
  let line : ℝ → TwoRestartPhaseCoefficientState r :=
    fun s ↦ c₀ + s • v
  let weight := twoRestartPhaseCoefficientChartToWeight source q
  let w₀ : CoreWeight r := weight c₀
  let returnWeight : ℝ → CoreWeight r := fun s ↦
    twoRestartPhaseMonicTwoBlockReturn source q (line s)
  let C₀ := twoRestartGeneralFactorC source q c₀
  let k := 2 * (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u / C₀
  let targetCoeff : ℝ → TwoRestartPhaseCoefficientState r := fun s ↦
    (c₀.1 + k * s, (line s).2)
  let targetWeight : ℝ → CoreWeight r := fun s ↦
    weight (targetCoeff s)
  let returnShape :=
    twoRestartGeneralPureNormalReturnShapeCurve source q c₀ v
  let shiftedShape :=
    twoRestartGeneralPureNormalShiftedShapeCurve source q u c₀ v
  let returned :=
    twoRestartGeneralPureNormalReturnedWeightTangent source q u c₀ v
  let normalizeCurve (W : ℝ → CoreWeight r) : ℝ → CoreWeight r :=
    fun s i ↦ W s i / ∑ j, W s j
  let normalizedTangent : CoreWeight r := fun i ↦
    returned i - w₀ i * ∑ j, returned j
  have h₀ := hopen.self_of_nhds
  have hline₀ : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hlineTendsto : Tendsto line (nhds 0) (nhds c₀) := by
    simpa only [hline₀] using hline.continuousAt.tendsto
  have eregular : ∀ᶠ s in nhds (0 : ℝ),
      TwoRestartPhaseTwoStepRegularData source q (line s) :=
    hlineTendsto.eventually hopen
  have hshapes := hasDerivAt_twoRestartGeneralPureNormal_shapes
    h₀.parameter_mem h₀.incoming_eval_ne h₀.incoming_raw_sum_ne
      h₀.partner_raw_det_ne h₀.factorC_ne hU hroot_ne hv
  have hva : v.1 = 0 :=
    (twoRestartPhaseCoordinateMap_fderiv_pureNormal_factorIdentity_general
      source h₀.parameter_mem c₀ h₀.incoming_eval_ne
        h₀.partner_raw_det_ne u hv).1
  have hrootLine (s : ℝ) : (line s).1 = c₀.1 := by
    simp [line, hva]
  have hshapeZero := twoRestartGeneralPureNormal_shapes_zero
    (u := u) (v := v) h₀.parameter_mem h₀.incoming_eval_ne
      h₀.partner_raw_det_ne h₀.factorC_ne hU hroot_ne
  have hsum₀ : ∑ i : Fin (r + 2), w₀ i = 1 := by
    simpa only [w₀, weight,
      twoRestartPhaseCoefficientChartToWeight] using
      twoRestartPhaseCoefficientWeight_sum_eq_one
        h₀.incoming_raw_sum_ne
  have hreturnNormalized :
      HasDerivAt (normalizeCurve returnShape) normalizedTangent 0 := by
    simpa only [normalizeCurve, returnShape, returned, normalizedTangent,
      w₀] using
        hasDerivAt_normalizeFiniteWeight hshapes.1 hshapeZero.1 hsum₀
  have hshiftNormalized :
      HasDerivAt (normalizeCurve shiftedShape) normalizedTangent 0 := by
    simpa only [normalizeCurve, shiftedShape, returned, normalizedTangent,
      w₀] using
        hasDerivAt_normalizeFiniteWeight hshapes.2 hshapeZero.2 hsum₀
  have ereturn : returnWeight =ᶠ[nhds 0] normalizeCurve returnShape := by
    filter_upwards [eregular] with s hs
    have ht := twoRestartPhase_monicSquaredWeightReturn_eq_normalized_shape
      hs.parameter_mem hs.incoming_eval_ne hs.incoming_raw_sum_ne
        hs.incoming_weight_det_ne hs.partner_raw_det_ne
        (by simpa only [twoRestartGeneralFactorC] using hs.factorC_ne)
        hs.partner_eval_ne hs.successor_raw_sum_ne
        hs.successor_weight_det_ne hs.incoming_energy_ne hs.successor_energy_ne
        (Cscale := C₀) h₀.factorC_ne
    simpa only [returnWeight, twoRestartPhaseMonicTwoBlockReturn,
      normalizeCurve, returnShape,
      twoRestartGeneralPureNormalReturnShapeCurve, line, weight,
      div_eq_mul_inv] using ht
  have hreturnWeight : HasDerivAt returnWeight normalizedTangent 0 :=
    hreturnNormalized.congr_of_eventuallyEq ereturn
  have eshift : targetWeight =ᶠ[nhds 0] normalizeCurve shiftedShape := by
    filter_upwards [eregular] with s hs
    have ht := twoRestartGeneralPureNormal_normalizedShiftedShape_eq_weight
      (source := source) (q := q) (a := c₀.1) (a' := c₀.1 + k * s)
      (c := line s) (hcroot := hrootLine s)
      (hraw := by
        simpa only [hrootLine s] using hs.incoming_raw_sum_ne)
      (hroot_ne := hroot_ne)
    symm
    simpa only [targetWeight, targetCoeff, weight, normalizeCurve,
      shiftedShape, twoRestartGeneralPureNormalShiftedShapeCurve,
      k, C₀] using ht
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
  have hcanonical : generalMonicPolynomial r c₀.2 =
      canonicalMonicPolynomial r (source.germ.coreRoot q) w₀ := by
    exact twoRestartPhaseCoefficientPolynomial_eq_canonical
      h₀.parameter_mem
      (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c₀.2)
      h₀.incoming_eval_ne
      (by simpa only [w₀, weight,
        twoRestartPhaseCoefficientChartToWeight] using
          h₀.incoming_weight_det_ne)
  have hscale : twoRestartRecoveredCoefficientScale source q w₀
      (canonicalMonicPolynomial r (source.germ.coreRoot q) w₀) ≠ 0 := by
    rw [← hcanonical]
    change twoRestartRecoveredCoefficientScale source q
      (twoRestartPhaseCoefficientWeight source q c₀.1
        (generalMonicPolynomial r c₀.2))
      (generalMonicPolynomial r c₀.2) ≠ 0
    rw [twoRestartRecoveredCoefficientScale_coefficientWeight
      h₀.parameter_mem h₀.incoming_eval_ne]
    exact inv_ne_zero h₀.incoming_raw_sum_ne
  let decoder := twoRestartPhaseWeightToCoefficientChart source q
  have hdecoder : AnalyticAt ℝ decoder w₀ := by
    simpa only [decoder] using
      twoRestartPhaseWeightToCoefficientChart_analyticAt
        (by simpa only [w₀, weight] using h₀.incoming_weight_det_ne)
        hscale
  let decodedTangent := (fderiv ℝ decoder w₀) normalizedTangent
  have hdecodedReturn : HasDerivAt (decoder ∘ returnWeight)
      decodedTangent 0 :=
    hdecoder.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hreturnWeight hreturnWeightZero.symm
  have hdecodedTarget : HasDerivAt (decoder ∘ targetWeight)
      decodedTangent 0 :=
    hdecoder.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 htargetWeight htargetWeightZero.symm
  have htargetLine : HasDerivAt targetCoeff (k, v.2) 0 := by
    have hfirst := (hasDerivAt_const_mul (x := (0 : ℝ)) k).add_const c₀.1
    have hfirst' : HasDerivAt (fun s : ℝ ↦ c₀.1 + k * s) k 0 := by
      simpa only [add_comm] using hfirst
    have hsecond : HasDerivAt (fun s ↦ (line s).2) v.2 0 := by
      apply hasDerivAt_pi.2
      intro j
      simpa [line] using
        ((hasDerivAt_id (x := (0 : ℝ))).mul_const (v.2 j)).const_add
          (c₀.2 j)
    simpa only [targetCoeff] using hfirst'.prodMk hsecond
  have htargetTendsto : Tendsto targetCoeff (nhds 0) (nhds c₀) := by
    have hzero : targetCoeff 0 = c₀ := by
      apply Prod.ext
      · simp [targetCoeff]
      · simp [targetCoeff, hline₀]
    simpa only [hzero] using htargetLine.continuousAt.tendsto
  have eregularTarget : ∀ᶠ s in nhds (0 : ℝ),
      TwoRestartPhaseTwoStepRegularData source q (targetCoeff s) :=
    htargetTendsto.eventually hopen
  have etargetDecoded : targetCoeff =ᶠ[nhds 0]
      (decoder ∘ targetWeight) := by
    filter_upwards [eregularTarget] with s hs
    change targetCoeff s = decoder (weight (targetCoeff s))
    symm
    exact twoRestartPhaseWeightToCoefficientChart_chartToWeight
      hs.parameter_mem hs.incoming_eval_ne hs.incoming_raw_sum_ne
        hs.incoming_weight_det_ne
  have htargetDecoded : HasDerivAt targetCoeff decodedTangent 0 :=
    hdecodedTarget.congr_of_eventuallyEq etargetDecoded
  have hresult : HasDerivAt (decoder ∘ returnWeight) (k, v.2) 0 :=
    hdecodedReturn.congr_deriv (htargetDecoded.unique htargetLine)
  change HasDerivAt (decoder ∘ returnWeight) (k, v.2) 0
  exact hresult

/-- At the moving `P(q)` sheet, changing only the recovery root
changes only the displayed root coordinate of the factor chart. -/
theorem twoRestartPhaseCoordinateMap_fderiv_rootOnly_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    {q a k : ℝ} (hq : q ∈ source.parameterDomain)
    (hdetQ : ∀ᶠ a' in nhds a,
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a')).det ≠ 0) :
    (fderiv ℝ (twoRestartPhaseCoordinateMap source q)
      (twoRestartPhaseCoefficientBase source q a))
        (k, (0 : Fin r → ℝ)) =
      (k, (0 : Fin r → ℝ)) := by
  let phi := twoRestartPhaseCoordinateMap source q
  let rootLine : ℝ → TwoRestartPhaseCoefficientState r := fun s ↦
    twoRestartPhaseCoefficientBase source q (a + k * s)
  let target : TwoRestartPhaseCoefficientState r :=
    (k, (0 : Fin r → ℝ))
  let explicit : ℝ → TwoRestartPhaseFactorState r := fun s ↦
    twoRestartPhaseIntrinsicBase source q (a + k * s)
  have hrootScalar : HasDerivAt (fun s : ℝ ↦ a + k * s) k 0 := by
    simpa only [add_comm] using
      (hasDerivAt_const_mul (x := (0 : ℝ)) k).add_const a
  have hrootLine : HasDerivAt rootLine target 0 := by
    apply HasDerivAt.prodMk hrootScalar
    apply hasDerivAt_pi.2
    intro j
    exact hasDerivAt_const 0 _
  have hrootLineZero : rootLine 0 =
      twoRestartPhaseCoefficientBase source q a := by
    simp [rootLine, twoRestartPhaseCoefficientBase]
  have hdetQ₀ := hdetQ.self_of_nhds
  have hphiAnalytic : AnalyticAt ℝ phi
      (twoRestartPhaseCoefficientBase source q a) := by
    simpa only [phi] using
      twoRestartPhaseCoordinateMap_analyticAt_base source hq a hdetQ₀
  have hphiRoot : HasDerivAt (phi ∘ rootLine)
      ((fderiv ℝ phi
        (twoRestartPhaseCoefficientBase source q a)) target) 0 :=
    hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hrootLine hrootLineZero.symm
  have hscalarTendsto : Tendsto (fun s : ℝ ↦ a + k * s)
      (nhds 0) (nhds a) := by
    simpa using hrootScalar.continuousAt.tendsto
  have hdetLine : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q
          (a + k * s))).det ≠ 0 :=
    hscalarTendsto.eventually hdetQ
  have heq : (phi ∘ rootLine) =ᶠ[nhds 0] explicit := by
    filter_upwards [hdetLine] with s hs
    simpa only [Function.comp_apply, phi, rootLine, explicit] using
      twoRestartPhaseCoordinateMap_base source hq (a + k * s) hs
  have hexplicit : HasDerivAt explicit target 0 := by
    apply HasDerivAt.prodMk hrootScalar
    apply hasDerivAt_pi.2
    intro j
    exact hasDerivAt_const 0 _
  have hphiExplicit : HasDerivAt (phi ∘ rootLine) target 0 :=
    hexplicit.congr_of_eventuallyEq heq
  have hu := hphiRoot.unique hphiExplicit
  simpa only [phi, target] using hu

set_option maxHeartbeats 12000000 in
/-- The monic two-block return has the source pure-normal
column in factor coordinates at every regular moving `P(q)` sheet. -/
theorem hasDerivAt_twoRestartPureNormal_factorReturn_base
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a u : ℝ} (hq : q ∈ source.parameterDomain)
    (hcoprime : IsCoprime (source.P q) (source.Q q))
    (hdetQ :
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a)).det ≠ 0)
    (hdetQ_eventually : ∀ᶠ a' in nhds a,
      (finiteMomentGram r (source.germ.coreRoot q)
        (scalarHopfPhaseWeightQ source.P source.germ.coreRoot q a')).det ≠ 0)
    (hregular : ∀ᶠ c in nhds
        (twoRestartPhaseCoefficientBase source q a),
      TwoRestartPhaseTwoStepRegularData source q c)
    (hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠ a) :
    let c₀ := twoRestartPhaseCoefficientBase source q a
    let v := (twoRestartPhaseCoordinateLinearEquiv
      source hq a hcoprime hdetQ).symm
        (twoRestartPureNormalFactorDirection u)
    let k := 2 * (scalarHopfDelta source.germ.coreRoot q).eval a * u / source.C0
    HasDerivAt
      ((twoRestartPhaseCoordinateMap source q) ∘ fun s : ℝ ↦
        twoRestartPhaseWeightToCoefficientChart source q
          (twoRestartPhaseMonicTwoBlockReturn source q (c₀ + s • v)))
      (k, (twoRestartPureNormalFactorDirection u).2) 0 := by
  dsimp only
  let c₀ := twoRestartPhaseCoefficientBase source q a
  let phi := twoRestartPhaseCoordinateMap source q
  let e := twoRestartPhaseCoordinateLinearEquiv
    source hq a hcoprime hdetQ
  let normal := twoRestartPureNormalFactorDirection (r := r) u
  let v := e.symm normal
  let C₀ := twoRestartGeneralFactorC source q c₀
  let k := 2 * (scalarHopfDelta source.germ.coreRoot q).eval a * u / source.C0
  let returnCoeff : ℝ → TwoRestartPhaseCoefficientState r := fun s ↦
    twoRestartPhaseWeightToCoefficientChart source q
      (twoRestartPhaseMonicTwoBlockReturn source q (c₀ + s • v))
  have hv : (fderiv ℝ phi c₀) v = normal := by
    change (e : TwoRestartPhaseCoefficientState r →L[ℝ]
      TwoRestartPhaseFactorState r) (e.symm normal) = normal
    exact e.apply_symm_apply normal
  have hmapBase := twoRestartPhaseCoordinateMap_base source hq a hdetQ
  have hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c₀.1
      (generalMonicPolynomial r c₀.2)
      (twoRestartPhasePartnerPolynomial source q c₀.1
        (generalMonicPolynomial r c₀.2)) = 0 := by
    have hu := congrFun (congrArg Prod.snd hmapBase)
      (⟨0, lt_of_lt_of_le (by norm_num) source.restart_ge_four⟩ : Fin r)
    simpa [phi, c₀, twoRestartPhaseCoordinateMap,
      twoRestartPhaseCoefficientPartner,
      twoRestartPhaseIncomingPolynomial,
      twoRestartPhaseIntrinsicBase,
      twoRestartPhaseFactorCoordinates] using hu
  have hC₀ : C₀ = source.C0 := by
    have hc := congrFun (congrArg Prod.snd hmapBase)
      (⟨1, lt_of_lt_of_le (by norm_num) source.restart_ge_four⟩ : Fin r)
    simpa [phi, C₀, c₀, twoRestartGeneralFactorC,
      twoRestartPhaseCoordinateMap,
      twoRestartPhaseCoefficientPartner,
      twoRestartPhaseIncomingPolynomial,
      twoRestartPhaseIntrinsicBase,
      twoRestartPhaseFactorCoordinates] using hc
  have hcoeff : HasDerivAt returnCoeff
      (2 * (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u / C₀,
        v.2) 0 := by
    simpa only [returnCoeff, phi, normal, v, C₀] using
      hasDerivAt_twoRestartGeneralPureNormal_decodedTwoBlockReturn
        hregular hU (by simpa only [c₀,
          twoRestartPhaseCoefficientBase] using hroot_ne) hv
  have hcoeffZero : returnCoeff 0 = c₀ := by
    have h₀ := hregular.self_of_nhds
    let returnWeight := twoRestartPhaseMonicTwoBlockReturn source q c₀
    have hshapeZero := twoRestartGeneralPureNormal_shapes_zero
      (u := u) (v := v) h₀.parameter_mem h₀.incoming_eval_ne
        h₀.partner_raw_det_ne h₀.factorC_ne hU
        (by simpa only [c₀, twoRestartPhaseCoefficientBase] using hroot_ne)
    have hsum : ∑ i : Fin (r + 2),
        twoRestartPhaseCoefficientChartToWeight source q c₀ i = 1 := by
      simpa only [twoRestartPhaseCoefficientChartToWeight] using
        twoRestartPhaseCoefficientWeight_sum_eq_one
          h₀.incoming_raw_sum_ne
    have hreturnNormalized : returnWeight = fun i ↦
        twoRestartGeneralPureNormalReturnShapeCurve
            source q c₀ v 0 i /
          ∑ j, twoRestartGeneralPureNormalReturnShapeCurve
            source q c₀ v 0 j := by
      have ht := twoRestartPhase_monicSquaredWeightReturn_eq_normalized_shape
        h₀.parameter_mem h₀.incoming_eval_ne h₀.incoming_raw_sum_ne
          h₀.incoming_weight_det_ne h₀.partner_raw_det_ne
          (by simpa only [twoRestartGeneralFactorC] using h₀.factorC_ne)
          h₀.partner_eval_ne h₀.successor_raw_sum_ne
          h₀.successor_weight_det_ne h₀.incoming_energy_ne
          h₀.successor_energy_ne (Cscale := C₀) h₀.factorC_ne
      simpa only [returnWeight, twoRestartPhaseMonicTwoBlockReturn,
        twoRestartGeneralPureNormalReturnShapeCurve, zero_smul,
        add_zero] using ht
    have hreturn : returnWeight =
        twoRestartPhaseCoefficientChartToWeight source q c₀ := by
      have hshape₀' : twoRestartGeneralPureNormalReturnShapeCurve
          source q c₀ v 0 =
            twoRestartPhaseCoefficientChartToWeight source q c₀ := by
        simpa only [c₀] using hshapeZero.1
      rw [hreturnNormalized, hshape₀', hsum]
      funext i
      simp
    simp only [returnCoeff, zero_smul, add_zero]
    change twoRestartPhaseWeightToCoefficientChart source q
      returnWeight = c₀
    rw [hreturn]
    exact twoRestartPhaseWeightToCoefficientChart_chartToWeight
      h₀.parameter_mem h₀.incoming_eval_ne h₀.incoming_raw_sum_ne
        h₀.incoming_weight_det_ne
  have hphiAnalytic : AnalyticAt ℝ phi c₀ := by
    simpa only [phi, c₀] using
      twoRestartPhaseCoordinateMap_analyticAt_base source hq a hdetQ
  have hcomposed : HasDerivAt (phi ∘ returnCoeff)
      ((fderiv ℝ phi c₀)
        (2 * (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u / C₀,
          v.2)) 0 :=
    hphiAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcoeff hcoeffZero.symm
  have hva : v.1 = 0 :=
    (twoRestartPhaseCoordinateMap_fderiv_pureNormal_factorIdentity_general
      source hq c₀ hregular.self_of_nhds.incoming_eval_ne
        hregular.self_of_nhds.partner_raw_det_ne u hv).1
  have hvsplit : (fderiv ℝ phi c₀) (0, v.2) = normal := by
    have hveq : v = (0, v.2) := by
      exact Prod.ext hva (by rfl)
    rw [← hveq]
    exact hv
  have hrootColumn : (fderiv ℝ phi c₀) (k, (0 : Fin r → ℝ)) =
      (k, (0 : Fin r → ℝ)) := by
    simpa only [phi, c₀] using
      twoRestartPhaseCoordinateMap_fderiv_rootOnly_base
        source hq hdetQ_eventually
  have hderiv : (fderiv ℝ phi c₀)
      (2 * (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u / C₀,
        v.2) = (k, normal.2) := by
    have hinput :
        (2 * (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u / C₀,
          v.2) = (k, (0 : Fin r → ℝ)) + (0, v.2) := by
      apply Prod.ext
      · simp [k, C₀, c₀,
          twoRestartPhaseCoefficientBase, hC₀]
      · simp
    rw [hinput, map_add, hrootColumn, hvsplit]
    apply Prod.ext
    · simp [normal, twoRestartPureNormalFactorDirection]
    · simp
  apply hcomposed.congr_deriv
  exact hderiv

end

end ProofProject
