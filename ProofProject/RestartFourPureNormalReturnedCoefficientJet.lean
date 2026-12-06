module

public import ProofProject.RestartFourPureNormalWeightJet
public import ProofProject.RestartFourUnnormalizedReturnFirstJet
public import ProofProject.RestartFourCurrentIntrinsicTwoStepGerm

@[expose] public section


/-!
# The pure-normal returned coefficient jet

This file passes from the normalization-free two-block calculation to the
normalized phase return, and then decodes the returned coefficient
state. The key point is that normalization removes every common scalar, so
the two-block multiplier computed in `RestartFourPureNormalWeightJet` is the
only first-order datum that remains.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

local notation "RestartFourCoreWeight" => (Fin 6 → ℝ)

set_option maxHeartbeats 3000000 in
/-- On the open two-step locus, the normalized return is the
normalization of the explicit incoming-times-partner multiplier shape. -/
theorem RestartFourPhaseTwoStepRegularData.squaredWeightReturn_eq_normalized_phaseShape
    {d : RestartFourAlgebraicData}
    {q : ℝ} {c : RestartFourPhaseCoefficientState}
    (h : RestartFourPhaseTwoStepRegularData d (q, c)) :
    let w := restartFourPhaseCoefficientChartToWeight d q c
    let A := generalMonicPolynomial 4 c.2
    let B := restartFourPhaseCoefficientPartner d q c
    generalSquaredWeightMap 4 (restartFourCoreRoot d q)
        (generalSquaredWeightMap 4 (restartFourCoreRoot d q) w) =
      fun i ↦
        (w i * (A.eval (restartFourCoreRoot d q i) *
          B.eval (restartFourCoreRoot d q i)) ^ 2 / restartFourC ^ 2) /
        ∑ j : Fin 6,
          w j * (A.eval (restartFourCoreRoot d q j) *
            B.eval (restartFourCoreRoot d q j)) ^ 2 / restartFourC ^ 2 := by
  dsimp only
  let lam := restartFourCoreRoot d q
  let A := generalMonicPolynomial 4 c.2
  let w := restartFourPhaseCoefficientChartToWeight d q c
  let partnerRaw := restartFourPhasePartnerRawWeight d q c.1 A
  let nu := restartFourPhaseCoefficientNormalizer d q c.1 A
  let raw := degreeFourUnnormalizedNextWeight lam w
  let B := restartFourPhaseCoefficientPartner d q c
  let shape : Fin 6 → ℝ := fun i ↦
    w i * (A.eval (lam i) * B.eval (lam i)) ^ 2
  have hnu : nu ≠ 0 := by
    exact inv_ne_zero h.first.incoming_raw_sum_ne
  have hA : A = canonicalMonicPolynomial 4 lam w := by
    exact restartFourPhasePolynomial_eq_canonicalMonicPolynomial
      h.first.core_injective
      (generalMonicPolynomial_isMonicOfDegree (by norm_num) c.2)
      (by simpa only [A, lam] using h.first.incoming_eval_ne)
      (by simpa only [w, A, lam,
          restartFourPhaseCoefficientChartToWeight] using
        h.first.incoming_weight_det_ne)
  have hrawEq : raw = fun i ↦ nu * partnerRaw i := by
    funext i
    simp only [raw, degreeFourUnnormalizedNextWeight]
    rw [← hA]
    simp only [w, nu, partnerRaw, A,
      restartFourPhaseCoefficientChartToWeight,
      restartFourPhaseCoefficientWeight,
      restartFourPhasePartnerRawWeight]
    ring
  have hdetRaw : (finiteMomentGram 4 lam raw).det ≠ 0 := by
    rw [hrawEq]
    exact restartFour_finiteMomentGram_const_mul_det_ne_zero hnu
      (by simpa only [partnerRaw, A, lam] using
        h.first.partner_raw_det_ne)
  have hB : B = canonicalMonicPolynomial 4 lam raw := by
    have hdetScaled :
        (finiteMomentGram 4 lam (fun i ↦ nu * partnerRaw i)).det ≠ 0 := by
      simpa only [← hrawEq] using hdetRaw
    change canonicalMonicPolynomial 4 lam partnerRaw =
      canonicalMonicPolynomial 4 lam raw
    rw [hrawEq, canonicalMonicPolynomial_commonScale hnu
      (by simpa only [partnerRaw, A, lam] using
        h.first.partner_raw_det_ne) hdetScaled]
  have hshape : degreeFourUnnormalizedReturnShape lam w = shape := by
    funext i
    change w i *
        ((canonicalMonicPolynomial 4 lam w).eval (lam i) *
          (canonicalMonicPolynomial 4 lam raw).eval (lam i)) ^ 2 =
      shape i
    rw [← hA, ← hB]
  have hfirst : generalSquaredWeightMap 4 lam w =
      restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseSuccessorState d q c) := by
    rw [generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
      4 lam w h.first_zero]
    simpa only [lam, w] using h.first.monicSquaredWeightMap_eq_successorWeight
  have hdetFirst : (finiteMomentGram 4 lam
      (generalSquaredWeightMap 4 lam w)).det ≠ 0 := by
    rw [hfirst]
    simpa only [lam] using h.second.incoming_weight_det_ne
  have hzeroFirst :
      (canonicalMonicPolynomial 4 lam
        (generalSquaredWeightMap 4 lam w)).eval 0 ≠ 0 := by
    rw [hfirst]
    simpa only [lam] using h.second_zero
  have hreturn :=
    generalSquaredWeightMap_twice_eq_normalized_degreeFourReturnShape
      (lam := lam) (w := w) h.first.incoming_weight_det_ne
        h.first_zero h.first.incoming_energy_ne hdetRaw hdetFirst hzeroFirst
  rw [hshape] at hreturn
  have hC : restartFourC ^ 2 ≠ 0 := by
    exact pow_ne_zero _ (by norm_num [restartFourC])
  calc
    generalSquaredWeightMap 4 lam (generalSquaredWeightMap 4 lam w) =
        fun i ↦ shape i / ∑ j, shape j := hreturn
    _ = fun i ↦ (shape i / restartFourC ^ 2) /
          ∑ j, shape j / restartFourC ^ 2 := by
      symm
      simpa only [div_eq_inv_mul, mul_comm] using
        (normalizeFiniteRestriction_commonScale shape
          (c := (restartFourC ^ 2)⁻¹) (inv_ne_zero hC))

/-- Normalizing the comparison shape is exactly the coefficient-chart
weight with only the recovery root shifted. -/
theorem restartFourPureNormal_normalizedShiftedShape_eq_weight
    {d : RestartFourAlgebraicData} {q a a' : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hcroot : c.1 = a)
    (hraw : (∑ i : Fin 6,
      restartFourPhaseCoefficientRawWeight d q a
        (generalMonicPolynomial 4 c.2) i) ≠ 0)
    (hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a) :
    let w := restartFourPhaseCoefficientChartToWeight d q c
    let shape : Fin 6 → ℝ := fun i ↦ w i *
      ((restartFourCoreRoot d q i - a') /
        (restartFourCoreRoot d q i - a))
    (fun i ↦ shape i / ∑ j, shape j) =
      restartFourPhaseCoefficientChartToWeight d q (a', c.2) := by
  dsimp only
  let A := generalMonicPolynomial 4 c.2
  let raw : Fin 6 → ℝ :=
    restartFourPhaseCoefficientRawWeight d q a A
  let raw' : Fin 6 → ℝ :=
    restartFourPhaseCoefficientRawWeight d q a' A
  let nu := restartFourPhaseCoefficientNormalizer d q a A
  let w := restartFourPhaseCoefficientChartToWeight d q c
  let shape : Fin 6 → ℝ := fun i ↦ w i *
    ((restartFourCoreRoot d q i - a') /
      (restartFourCoreRoot d q i - a))
  have hnu : nu ≠ 0 := inv_ne_zero hraw
  have hshape : shape = fun i ↦ nu * raw' i := by
    funext i
    let xi := restartFourCoreRoot d q i
    have hne : xi - a ≠ 0 := sub_ne_zero.mpr (hroot_ne i)
    change restartFourPhaseCoefficientChartToWeight d q c i *
        ((xi - a') / (xi - a)) =
      restartFourPhaseCoefficientNormalizer d q a A *
        restartFourPhaseCoefficientRawWeight d q a' A i
    rw [restartFourPhaseCoefficientChartToWeight,
      restartFourPhaseCoefficientWeight, hcroot]
    simp only [restartFourPhaseCoefficientRawWeight]
    change nu * ((xi - a) /
        (A.eval xi * (restartFourDelta d q).derivative.eval xi)) *
          ((xi - a') / (xi - a)) =
      nu * ((xi - a') /
        (A.eval xi * (restartFourDelta d q).derivative.eval xi))
    field_simp [hne]
  calc
    (fun i ↦ shape i / ∑ j, shape j) =
        fun i ↦ raw' i / ∑ j, raw' j := by
      rw [hshape]
      exact normalizeFiniteRestriction_commonScale raw' hnu
    _ = restartFourPhaseCoefficientChartToWeight d q (a', c.2) := by
      funext i
      simp only [restartFourPhaseCoefficientChartToWeight,
        restartFourPhaseCoefficientWeight,
        restartFourPhaseCoefficientNormalizer, raw', A]
      rw [div_eq_inv_mul]

/-- Both comparison shapes are based at the displayed fixed-sheet weight. -/
theorem restartFourPureNormal_shapes_zero
    {d : RestartFourAlgebraicData} {q a u : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0)
    (hroot_ne : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (v : RestartFourPhaseCoefficientState) :
    restartFourPureNormalReturnShapeCurve d q
        (restartFourPhaseCoefficientBase a) v 0 =
        restartFourWeightP d q a ∧
      restartFourPureNormalShiftedShapeCurve d q a u
        (restartFourPhaseCoefficientBase a) v 0 =
        restartFourWeightP d q a := by
  have hweight := (restartFourPhaseCoefficientWeight_P_eq_weightP
    (d := d) (q := q) (a := a) hfactor hcore).2
  have hpartner := restartFourPhaseCoefficientPartner_base_eq_Q
    (d := d) (q := q) (a := a) hfactor hcore hdetQ
  have hchartWeight : restartFourPhaseCoefficientChartToWeight d q
      (restartFourPhaseCoefficientBase a) =
        restartFourWeightP d q a := by
    change restartFourPhaseCoefficientWeight d q
        (restartFourPhaseCoefficientBase a).1
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a).2) = _
    rw [restartFourPhaseCoefficientBase_polynomial]
    change restartFourPhaseCoefficientWeight d q a restartFourP = _
    exact hweight
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  constructor
  · funext i
    simp only [restartFourPureNormalReturnShapeCurve, zero_smul, add_zero,
      restartFourPhaseCoefficientBase_polynomial]
    rw [hchartWeight, hpartner,
      restartFour_coreRoot_product_eq_C hfactor i]
    field_simp [hC]
  · funext i
    have hne : restartFourCoreRoot d q i - a ≠ 0 :=
      sub_ne_zero.mpr (hroot_ne i)
    simp only [restartFourPureNormalShiftedShapeCurve, zero_smul, add_zero,
      mul_zero, add_zero]
    rw [hchartWeight]
    field_simp [hne]

set_option maxHeartbeats 5000000 in
/-- On any regular fixed-sheet germ, a pure intrinsic-normal input returns
with the same polynomial-coefficient tangent and with the recovery-root shear
`2 Δ(a) u / C`. This is the coefficient-state form of the two-restart expansion, with
the precise local regularity needed to differentiate the two phase
successors made explicit. -/
theorem hasDerivAt_restartFourPureNormal_twoSuccessorState_of_regularGerm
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
      (fun s : ℝ ↦
        restartFourPhaseSuccessorState d q
          (restartFourPhaseSuccessorState d q
            (restartFourPhaseCoefficientBase a + s • v)))
      (2 * restartFourPureNormalRemainder d q a u /
        restartFourC, v.2) (0 : ℝ) := by
  let c₀ := restartFourPhaseCoefficientBase a
  let line : ℝ → RestartFourPhaseCoefficientState := fun s ↦ c₀ + s • v
  let rho := restartFourPureNormalRemainder d q a u
  let k := 2 * rho / restartFourC
  let wP := restartFourWeightP d q a
  let weight := restartFourPhaseCoefficientChartToWeight d q
  let returnWeight : ℝ → RestartFourCoreWeight := fun s ↦
    generalSquaredWeightMap 4 (restartFourCoreRoot d q)
      (generalSquaredWeightMap 4 (restartFourCoreRoot d q) (weight (line s)))
  let targetCoeff : ℝ → RestartFourPhaseCoefficientState := fun s ↦
    (a + k * s, (line s).2)
  let targetWeight : ℝ → RestartFourCoreWeight := fun s ↦
    weight (targetCoeff s)
  let returnShape := restartFourPureNormalReturnShapeCurve d q c₀ v
  let shiftedShape :=
    restartFourPureNormalShiftedShapeCurve d q a u c₀ v
  let normalizeCurve (W : ℝ → RestartFourCoreWeight) :
      ℝ → RestartFourCoreWeight := fun s i ↦ W s i / ∑ j, W s j
  let returnedTangent :=
    restartFourPureNormalReturnedWeightTangent d q a u v
  let normalizedTangent : RestartFourCoreWeight := fun i ↦
    returnedTangent i - wP i * ∑ j, returnedTangent j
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
      (finiteMomentGram 4 (restartFourCoreRoot d q) wP).det ≠ 0 := by
    have ht := hbase.first.incoming_weight_det_ne
    change (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientChartToWeight d q
        (restartFourPhaseCoefficientBase a))).det ≠ 0 at ht
    simpa only [wP, hweightP] using ht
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
  have hline₀ : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hva : v.1 = 0 := by
    exact (restartFourPhaseCoordinateMap_fderiv_pureNormal_split
      (d := d) (q := q) (a := a) (u := u)
        hfactor hcore hdetQ hv).1
  have hrootLine (s : ℝ) : (line s).1 = a := by
    simp [line, c₀, restartFourPhaseCoefficientBase, hva]
  have hcoeffLine : HasDerivAt (fun s ↦ (line s).2) v.2 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).mul_const (v.2 j)).const_add
        (c₀.2 j)
  have htargetFirstRaw :=
    (hasDerivAt_const_mul (x := (0 : ℝ)) k).add_const a
  have htargetPairRaw := htargetFirstRaw.prodMk hcoeffLine
  have htargetPairEq : targetCoeff =ᶠ[nhds 0]
      (fun s : ℝ ↦ (k * s + a, (line s).2)) := by
    filter_upwards with s
    simp only [targetCoeff]
    congr 1
    ring
  have htargetCoeff :=
    htargetPairRaw.congr_of_eventuallyEq htargetPairEq
  have hshapes := hasDerivAt_restartFourPureNormal_shapes
    (d := d) (q := q) (a := a) (u := u) hfactor hcore hdetQ
      hroot_ne hv
  have hshapeZero := restartFourPureNormal_shapes_zero
    (d := d) (q := q) (a := a) (u := u)
      hfactor hcore hdetQ hroot_ne v
  have hsumP : ∑ i : Fin 6, wP i = 1 := by
    simpa only [wP] using restartFourWeightP_sum_eq_one (a := a) hcore
  have hreturnNormalized :
      HasDerivAt (normalizeCurve returnShape) normalizedTangent 0 := by
    simpa only [normalizeCurve, returnShape, returnedTangent,
      normalizedTangent, wP] using
        HasDerivAt.normalizeFiniteWeight hshapes.1 hshapeZero.1 hsumP
  have hshiftNormalized :
      HasDerivAt (normalizeCurve shiftedShape) normalizedTangent 0 := by
    simpa only [normalizeCurve, shiftedShape, returnedTangent,
      normalizedTangent, wP] using
        HasDerivAt.normalizeFiniteWeight hshapes.2 hshapeZero.2 hsumP
  have hjointLine : Tendsto (fun s ↦ (q, line s)) (nhds 0)
      (nhds (q, c₀)) := by
    simpa only [hline₀] using
      (continuousAt_const.prodMk hline.continuousAt).tendsto
  have eregular : ∀ᶠ s in nhds (0 : ℝ),
      RestartFourPhaseOpenTripleData d (q, line s) :=
    hjointLine.eventually (by simpa only [c₀] using hregular)
  have ereturn : returnWeight =ᶠ[nhds 0] normalizeCurve returnShape := by
    filter_upwards [eregular] with s hs
    have hreg := hs.twoStepRegular hd
    simpa only [returnWeight, normalizeCurve, returnShape,
      restartFourPureNormalReturnShapeCurve, weight] using
        hreg.squaredWeightReturn_eq_normalized_phaseShape
  have hreturnWeight : HasDerivAt returnWeight normalizedTangent 0 :=
    hreturnNormalized.congr_of_eventuallyEq ereturn
  have eshift : targetWeight =ᶠ[nhds 0] normalizeCurve shiftedShape := by
    filter_upwards [eregular] with s hs
    have hrawLine := hs.first.incomingRawSum
    simp only [restartFourPhaseIncomingRawSum, hrootLine s] at hrawLine
    have ht := restartFourPureNormal_normalizedShiftedShape_eq_weight
      (d := d) (q := q) (a := a) (a' := a + k * s)
      (c := line s) (hrootLine s)
      hrawLine hroot_ne
    symm
    simpa only [targetWeight, targetCoeff, weight, normalizeCurve,
      shiftedShape, restartFourPureNormalShiftedShapeCurve, k, rho]
      using ht
  have htargetWeight : HasDerivAt targetWeight normalizedTangent 0 :=
    hshiftNormalized.congr_of_eventuallyEq eshift
  have hreturnNormZero : normalizeCurve returnShape 0 = wP := by
    change (fun i ↦ returnShape 0 i / ∑ j, returnShape 0 j) = wP
    rw [show returnShape 0 = wP by
      simpa only [returnShape, c₀, wP] using hshapeZero.1, hsumP]
    funext i
    simp
  have hshiftNormZero : normalizeCurve shiftedShape 0 = wP := by
    change (fun i ↦ shiftedShape 0 i / ∑ j, shiftedShape 0 j) = wP
    rw [show shiftedShape 0 = wP by
      simpa only [shiftedShape, c₀, wP] using hshapeZero.2, hsumP]
    funext i
    simp
  have hreturnWeightZero : returnWeight 0 = wP := by
    rw [ereturn.self_of_nhds, hreturnNormZero]
  have htargetWeightZero : targetWeight 0 = wP := by
    rw [eshift.self_of_nhds, hshiftNormZero]
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 := by
    intro hp
    have hprod := restartFour_coreRoot_product_eq_C hfactor i
    rw [hp, zero_mul] at hprod
    have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
    exact hC hprod.symm
  have hweightBase : weight c₀ = wP := by
    change restartFourPhaseCoefficientChartToWeight d q
      (restartFourPhaseCoefficientBase a) = restartFourWeightP d q a
    change restartFourPhaseCoefficientWeight d q
        (restartFourPhaseCoefficientBase a).1
        (generalMonicPolynomial 4
          (restartFourPhaseCoefficientBase a).2) = _
    rw [restartFourPhaseCoefficientBase_polynomial]
    change restartFourPhaseCoefficientWeight d q a restartFourP = _
    exact (restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).2
  have hdetCoefficient :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientWeight d q a restartFourP)).det ≠ 0 := by
    rw [(restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).2]
    exact hdetP
  have hscaleEq := restartFourPhaseCoefficientWeight_recoveredScale
    hcore restartFourP_isMonicOfDegree hPeval hdetCoefficient
  have hscaleP :
      degreeFourRecoveredScale (restartFourCoreRoot d q) wP ≠ 0 := by
    rw [show wP = restartFourPhaseCoefficientWeight d q a restartFourP by
      exact (restartFourPhaseCoefficientWeight_P_eq_weightP
        (d := d) (q := q) (a := a) hfactor hcore).2.symm,
      hscaleEq,
      (restartFourPhaseCoefficientWeight_P_eq_weightP
        (d := d) (q := q) (a := a) hfactor hcore).1]
    norm_num [restartFourC]
  let decoder := restartFourPhaseWeightToCoefficientChart d q
  have hdecoder : AnalyticAt ℝ decoder wP := by
    simpa only [decoder] using
      restartFourPhaseWeightToCoefficientChart_analyticAt hdetP hscaleP
  let decodedTangent := (fderiv ℝ decoder wP) normalizedTangent
  have hdecodedReturn : HasDerivAt (decoder ∘ returnWeight)
      decodedTangent 0 := by
    exact hdecoder.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hreturnWeight hreturnWeightZero.symm
  have hdecodedTarget : HasDerivAt (decoder ∘ targetWeight)
      decodedTangent 0 := by
    exact hdecoder.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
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
    rw [show returnWeight s =
        restartFourPhaseCoefficientChartToWeight d q (returnCoeff s) by
      simpa only [returnWeight, returnCoeff, weight] using hreturnChart]
    symm
    exact restartFourPhaseWeightToCoefficientChart_toWeight
      hreg.first.core_injective hreg.returned_eval_ne
        hreg.returned_raw_sum_ne hreg.returned_weight_det_ne
  have hjointTarget : Tendsto (fun s ↦ (q, targetCoeff s)) (nhds 0)
      (nhds (q, c₀)) := by
    have hconstq : ContinuousAt (fun _ : ℝ ↦ q) 0 := continuousAt_const
    have ht := (hconstq.prodMk htargetCoeff.continuousAt).tendsto
    change Tendsto (fun s : ℝ ↦ (q, targetCoeff s)) (nhds 0)
      (nhds (q, targetCoeff 0)) at ht
    have htargetZero : targetCoeff 0 = c₀ := by
      apply Prod.ext
      · simp [targetCoeff, c₀, restartFourPhaseCoefficientBase]
      · simp [targetCoeff, hline₀, c₀]
    rw [htargetZero] at ht
    exact ht
  have eregularTarget : ∀ᶠ s in nhds (0 : ℝ),
      RestartFourPhaseOpenTripleData d (q, targetCoeff s) :=
    hjointTarget.eventually (by simpa only [c₀] using hregular)
  have etargetDecoded : targetCoeff =ᶠ[nhds 0]
      (decoder ∘ targetWeight) := by
    filter_upwards [eregularTarget] with s hs
    change targetCoeff s = decoder (weight (targetCoeff s))
    symm
    exact restartFourPhaseWeightToCoefficientChart_toWeight
      (restartFourCoreRoot_injective_of_certificate hd hs.parameter_mem)
      (by simpa [restartFourPhaseIncomingEval] using
        hs.first.incomingEval)
      (by simpa [restartFourPhaseIncomingRawSum] using
        hs.first.incomingRawSum)
      (by simpa [restartFourPhaseIncomingWeightDet, weight] using
        hs.first.incomingWeightDet)
  have hreturnCoeff : HasDerivAt returnCoeff decodedTangent 0 :=
    hdecodedReturn.congr_of_eventuallyEq ereturnDecoded
  have htargetDecoded : HasDerivAt targetCoeff decodedTangent 0 :=
    hdecodedTarget.congr_of_eventuallyEq etargetDecoded
  have hresult : HasDerivAt returnCoeff (k, v.2) 0 :=
    hreturnCoeff.congr_deriv (htargetDecoded.unique htargetCoeff)
  simpa only [returnCoeff, line, c₀, k, rho] using hresult

set_option maxHeartbeats 5000000 in
/-- At the certified phase, a pure intrinsic-normal input returns with the
same polynomial-coefficient tangent and with the recovery-root shear
`2 Δ(a) u / C`. -/
theorem hasDerivAt_restartFourPureNormal_twoSuccessorState
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {u : ℝ} {v : RestartFourPhaseCoefficientState}
    (hv : (fderiv ℝ
      (restartFourPhaseCoordinateMap d d.qStar)
      (restartFourPhaseCoefficientBase (d.alpha d.qStar))) v =
        (0, ![u, 0, 0, 0])) :
    HasDerivAt
      (fun s : ℝ ↦
        restartFourPhaseSuccessorState d d.qStar
          (restartFourPhaseSuccessorState d d.qStar
            (restartFourPhaseCoefficientBase (d.alpha d.qStar) + s • v)))
      (2 * restartFourPureNormalRemainder d d.qStar
          (d.alpha d.qStar) u / restartFourC, v.2) (0 : ℝ) := by
  apply hasDerivAt_restartFourPureNormal_twoSuccessorState_of_regularGerm
    hd hd.2.2.2.2.2.2.1
      (restartFourCoreRoot_ne_alpha_of_certificate
        hd hd.2.2.2.2.2.2.1)
      (restartFourPhaseOpenTripleData_eventually hd)
      hv

end

end ProofProject
