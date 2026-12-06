module

public import ProofProject.TwoRestartBasePureNormalFactorJet

@[expose] public section


/-!
# Arbitrary-restart pure-normal return shape on a zero-normal sheet

This is the degree-uniform mixed-column calculation. It identifies the
first jet of the two-block multiplier shape with the first jet of a
pure recovery-root shift at every nearby regular zero-normal phase.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

local notation "CoreWeight" => (fun r : ℕ ↦ (Fin (r + 2) → ℝ))

/-- Factor scalar at an arbitrary coefficient phase. -/
def twoRestartGeneralFactorC
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (c : TwoRestartPhaseCoefficientState r) : ℝ :=
  twoRestartPhaseFactorC
    (scalarHopfDelta source.germ.coreRoot q) c.1
    (generalMonicPolynomial r c.2)
    (twoRestartPhasePartnerPolynomial source q c.1
      (generalMonicPolynomial r c.2))

/-- Two-block core multiplier shape divided by its fixed-sheet scalar. -/
def twoRestartGeneralPureNormalReturnShapeCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (c₀ v : TwoRestartPhaseCoefficientState r) (s : ℝ) :
    CoreWeight r :=
  let c := c₀ + s • v
  let A := generalMonicPolynomial r c.2
  let B := twoRestartPhasePartnerPolynomial source q c.1 A
  let w := twoRestartPhaseCoefficientChartToWeight source q c
  let C₀ := twoRestartGeneralFactorC source q c₀
  fun i ↦ w i * (A.eval (source.germ.coreRoot q i) *
    B.eval (source.germ.coreRoot q i)) ^ 2 / C₀ ^ 2

/-- Comparison shape obtained by shifting only the recovery root. -/
def twoRestartGeneralPureNormalShiftedShapeCurve
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q u : ℝ) (c₀ v : TwoRestartPhaseCoefficientState r) (s : ℝ) :
    CoreWeight r :=
  let c := c₀ + s • v
  let C₀ := twoRestartGeneralFactorC source q c₀
  let k := 2 * (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u / C₀
  let w := twoRestartPhaseCoefficientChartToWeight source q c
  fun i ↦ w i *
    ((source.germ.coreRoot q i - (c₀.1 + k * s)) /
      (source.germ.coreRoot q i - c₀.1))

/-- Common tangent of the original and shifted multiplier shapes. -/
def twoRestartGeneralPureNormalReturnedWeightTangent
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q u : ℝ) (c₀ v : TwoRestartPhaseCoefficientState r) :
    CoreWeight r :=
  let w := twoRestartPhaseCoefficientChartToWeight source q c₀
  let z := (fderiv ℝ
    (twoRestartPhaseCoefficientChartToWeight source q) c₀) v
  let C₀ := twoRestartGeneralFactorC source q c₀
  let k := 2 * (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u / C₀
  fun i ↦ z i - k * w i / (source.germ.coreRoot q i - c₀.1)

/-- On a regular zero-normal phase, incoming and partner polynomial values
multiply to the factor scalar at every core root. -/
theorem twoRestartGeneral_fixedSheet_product_at_coreRoot
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} (hq : q ∈ source.parameterDomain)
    {c : TwoRestartPhaseCoefficientState r}
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c.2).eval (source.germ.coreRoot q i) ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c.1
          (generalMonicPolynomial r c.2))).det ≠ 0)
    (hC : twoRestartGeneralFactorC source q c ≠ 0)
    (hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c.1
      (generalMonicPolynomial r c.2)
      (twoRestartPhasePartnerPolynomial source q c.1
        (generalMonicPolynomial r c.2)) = 0)
    (hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠ c.1)
    (i : Fin (r + 2)) :
    (generalMonicPolynomial r c.2).eval (source.germ.coreRoot q i) *
        (twoRestartPhasePartnerPolynomial source q c.1
          (generalMonicPolynomial r c.2)).eval (source.germ.coreRoot q i) =
      twoRestartGeneralFactorC source q c := by
  let A := generalMonicPolynomial r c.2
  let B := twoRestartPhasePartnerPolynomial source q c.1 A
  let C₀ := twoRestartGeneralFactorC source q c
  let xi := source.germ.coreRoot q i
  have hnext : (twoRestartPhaseSuccessorState source q c).1 = c.1 :=
    twoRestartPhaseSuccessorState_fst_eq_of_factorU_zero
      hq hAeval hdet (by simpa only [C₀, A, B,
        twoRestartGeneralFactorC] using hC)
      (by simpa only [A, B] using hU)
  have hid := twoRestartPhasePartner_coordinate_identity
    (source := source) (q := q) (a := c.1) (A := A)
      hq
      (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c.2)
      (by simpa only [A] using hAeval)
      (by simpa only [A] using hdet)
      (by simpa only [C₀, A, B, twoRestartGeneralFactorC] using hC)
  have heval := congrArg (fun P : ℝ[X] ↦ P.eval xi) hid
  have hdelta : (scalarHopfDelta source.germ.coreRoot q).eval xi = 0 := by
    unfold scalarHopfDelta
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [xi]
  have hnext' : twoRestartPhaseNextRecoveryRoot source q c.1 A B =
      c.1 := by
    simpa only [twoRestartPhaseSuccessorState, A, B] using hnext
  have hne : xi - c.1 ≠ 0 := sub_ne_zero.mpr (hroot_ne i)
  simp only [twoRestartPhaseFactorProduct, eval_mul, eval_add,
    eval_sub, eval_X, eval_C, hdelta, zero_mul, zero_add, hnext', A, B,
    C₀, twoRestartGeneralFactorC] at heval
  have hmul : (xi - c.1) * (A.eval xi * B.eval xi) =
      (xi - c.1) * C₀ := by
    dsimp only [A, B, C₀, twoRestartGeneralFactorC]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using heval
  have hresult := ((mul_eq_mul_left_iff).mp hmul).resolve_right hne
  simpa only [A, B, C₀, xi] using hresult

set_option maxHeartbeats 6000000 in
/-- At every regular zero-normal phase, the multiplier shape and
the shifted-root comparison have the same first jet. -/
theorem hasDerivAt_twoRestartGeneralPureNormal_shapes
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q u : ℝ} (hq : q ∈ source.parameterDomain)
    {c₀ v : TwoRestartPhaseCoefficientState r}
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c₀.2).eval (source.germ.coreRoot q i) ≠ 0)
    (hraw : (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q c₀.1
        (generalMonicPolynomial r c₀.2) i) ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c₀.1
          (generalMonicPolynomial r c₀.2))).det ≠ 0)
    (hC : twoRestartGeneralFactorC source q c₀ ≠ 0)
    (hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c₀.1
      (generalMonicPolynomial r c₀.2)
      (twoRestartPhasePartnerPolynomial source q c₀.1
        (generalMonicPolynomial r c₀.2)) = 0)
    (hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠ c₀.1)
    (hv : (fderiv ℝ (twoRestartPhaseCoordinateMap source q) c₀) v =
      twoRestartPureNormalFactorDirection u) :
    HasDerivAt
        (twoRestartGeneralPureNormalReturnShapeCurve source q c₀ v)
        (twoRestartGeneralPureNormalReturnedWeightTangent
          source q u c₀ v) 0 ∧
      HasDerivAt
        (twoRestartGeneralPureNormalShiftedShapeCurve
          source q u c₀ v)
        (twoRestartGeneralPureNormalReturnedWeightTangent
          source q u c₀ v) 0 := by
  let line : ℝ → TwoRestartPhaseCoefficientState r :=
    fun s ↦ c₀ + s • v
  let weight := twoRestartPhaseCoefficientChartToWeight source q
  let w₀ : CoreWeight r := weight c₀
  let wcurve : ℝ → CoreWeight r := fun s ↦ weight (line s)
  let z : CoreWeight r := (fderiv ℝ weight c₀) v
  let bcoeff := twoRestartPhasePartnerLowerCoefficients source q
  let db : Fin r → ℝ := (fderiv ℝ bcoeff c₀) v
  let pJet := twoRestartLowerVariationPolynomial v.2
  let qJet := twoRestartLowerVariationPolynomial db
  let A := generalMonicPolynomial r c₀.2
  let B := twoRestartPhasePartnerPolynomial source q c₀.1 A
  let C₀ := twoRestartGeneralFactorC source q c₀
  let rho := (scalarHopfDelta source.germ.coreRoot q).eval c₀.1 * u
  let k := 2 * rho / C₀
  let returned : CoreWeight r := fun i ↦
    z i - k * w₀ i / (source.germ.coreRoot q i - c₀.1)
  have hweightAnalytic : AnalyticAt ℝ weight c₀ :=
    twoRestartPhaseCoefficientChartToWeight_analyticAt hq hAeval hraw
  have hC₀ : C₀ ≠ 0 := by
    simpa only [C₀] using hC
  have hline0 : line 0 = c₀ := by simp [line]
  have hline : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add c₀
  have hwcurve : HasDerivAt wcurve z 0 := by
    change HasDerivAt (weight ∘ line) z 0
    simpa [z] using
      hweightAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hline0.symm
  have hwcurve0 : wcurve 0 = w₀ := by simp [wcurve, hline0, w₀]
  have hfactor :=
    (twoRestartPhaseCoordinateMap_fderiv_pureNormal_factorIdentity_general
      source hq c₀ hAeval hdet u hv).2
  have hva :=
    (twoRestartPhaseCoordinateMap_fderiv_pureNormal_factorIdentity_general
      source hq c₀ hAeval hdet u hv).1
  have hcoeffLine : HasDerivAt (fun s ↦ (line s).2) v.2 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).mul_const (v.2 j)).const_add
        (c₀.2 j)
  have hbAnalytic : AnalyticAt ℝ bcoeff c₀ := by
    simpa only [bcoeff] using
      twoRestartPhasePartnerLowerCoefficients_analyticAt_of_regular
        source hq c₀ hAeval hdet
  have hbLine : HasDerivAt (fun s ↦ bcoeff (line s)) db 0 := by
    change HasDerivAt (bcoeff ∘ line) db 0
    simpa only [db] using
      hbAnalytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
        0 hline hline0.symm
  have hA0 : generalMonicPolynomial r (line 0).2 = A := by rw [hline0]
  have hB0 : generalMonicPolynomial r (bcoeff (line 0)) = B := by
    rw [hline0]
    exact (twoRestartPhasePartnerPolynomial_eq_generalMonicPolynomial
      source q c₀).symm
  have hreturn : HasDerivAt
      (twoRestartGeneralPureNormalReturnShapeCurve source q c₀ v)
      returned 0 := by
    apply hasDerivAt_pi.2
    intro i
    let xi := source.germ.coreRoot q i
    have hwi : HasDerivAt (fun s ↦ wcurve s i) (z i) 0 := by
      have ht := hasFDerivAt_pi'.1 hwcurve.hasFDerivAt i
      simpa using ht.hasDerivAt
    have hAi := HasDerivAt.twoRestart_generalMonicPolynomial_eval
      hcoeffLine (t := xi)
    have hBi := HasDerivAt.twoRestart_generalMonicPolynomial_eval
      hbLine (t := xi)
    let ABcurve : ℝ → ℝ :=
      (fun s ↦ (generalMonicPolynomial r (line s).2).eval xi) *
        fun s ↦ (generalMonicPolynomial r (bcoeff (line s))).eval xi
    have hABraw := hAi.mul hBi
    change HasDerivAt ABcurve _ 0 at hABraw
    rw [hA0, hB0] at hABraw
    have hdelta : (scalarHopfDelta source.germ.coreRoot q).eval xi = 0 := by
      unfold scalarHopfDelta
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [xi]
    have hne : xi - c₀.1 ≠ 0 := sub_ne_zero.mpr (hroot_ne i)
    have hjet : pJet.eval xi * B.eval xi + A.eval xi * qJet.eval xi =
        -rho / (xi - c₀.1) := by
      have ht : (xi - c₀.1) *
          (pJet.eval xi * B.eval xi + A.eval xi * qJet.eval xi) = -rho := by
        simpa only [pJet, qJet, db, bcoeff, A, B, rho, hdelta,
          zero_mul, zero_sub] using hfactor xi
      exact (eq_div_iff hne).2 (by linarith)
    have hAB : HasDerivAt ABcurve (-rho / (xi - c₀.1)) 0 := by
      apply hABraw.congr_deriv
      simpa only [pJet, qJet, db] using hjet
    have hABzero : ABcurve 0 = C₀ := by
      change (generalMonicPolynomial r (line 0).2).eval xi *
        (generalMonicPolynomial r (bcoeff (line 0))).eval xi = C₀
      rw [hA0, hB0]
      simpa only [A, B, C₀, xi] using
        twoRestartGeneral_fixedSheet_product_at_coreRoot
          hq hAeval hdet hC hU hroot_ne i
    have hshape := (hwi.mul (hAB.pow 2)).div_const (C₀ ^ 2)
    change HasDerivAt
      (fun s ↦ twoRestartGeneralPureNormalReturnShapeCurve
        source q c₀ v s i) _ 0 at hshape
    have hshape' : HasDerivAt
        (fun s ↦ twoRestartGeneralPureNormalReturnShapeCurve
          source q c₀ v s i)
        ((z i * C₀ ^ 2 + w₀ i *
            (2 * C₀ * (-rho / (xi - c₀.1)))) / C₀ ^ 2) 0 := by
      apply hshape.congr_deriv
      change (z i * ABcurve 0 ^ 2 +
          wcurve 0 i * (2 * ABcurve 0 ^ (2 - 1) *
            (-rho / (xi - c₀.1)))) / C₀ ^ 2 = _
      rw [hABzero, hwcurve0]
      norm_num
    apply hshape'.congr_deriv
    change ((z i * C₀ ^ 2 + w₀ i *
          (2 * C₀ * (-rho / (xi - c₀.1)))) / C₀ ^ 2) =
      z i - k * w₀ i / (xi - c₀.1)
    dsimp only [k]
    field_simp [hC₀, hne]
    ring
  have hshift : HasDerivAt
      (twoRestartGeneralPureNormalShiftedShapeCurve
        source q u c₀ v) returned 0 := by
    apply hasDerivAt_pi.2
    intro i
    let xi := source.germ.coreRoot q i
    have hwi : HasDerivAt (fun s ↦ wcurve s i) (z i) 0 := by
      have ht := hasFDerivAt_pi'.1 hwcurve.hasFDerivAt i
      simpa using ht.hasDerivAt
    have hne : xi - c₀.1 ≠ 0 := sub_ne_zero.mpr (hroot_ne i)
    have hnumRaw :=
      ((hasDerivAt_const_mul (x := (0 : ℝ)) k).add_const c₀.1).const_sub xi
    have hnumEq : (fun s : ℝ ↦ xi - (c₀.1 + k * s)) =ᶠ[nhds 0]
        (fun s : ℝ ↦ xi - (k * s + c₀.1)) := by
      filter_upwards with s
      ring
    have hratio := (hnumRaw.congr_of_eventuallyEq hnumEq).div_const
      (xi - c₀.1)
    have hmul := hwi.mul hratio
    have hmulGeneral : HasDerivAt
        (fun s ↦ twoRestartGeneralPureNormalShiftedShapeCurve
          source q u c₀ v s i)
        (z i * ((xi - (c₀.1 + k * 0)) / (xi - c₀.1)) +
          wcurve 0 i * (-k / (xi - c₀.1))) 0 := by
      apply hmul.congr_of_eventuallyEq
      filter_upwards with s
      simp only [twoRestartGeneralPureNormalShiftedShapeCurve,
        wcurve, weight, line, C₀, k, rho]
      simp only [Pi.mul_apply]
      ring
    have hmul' : HasDerivAt
        (fun s ↦ twoRestartGeneralPureNormalShiftedShapeCurve
          source q u c₀ v s i)
        (z i - k * w₀ i / (xi - c₀.1)) 0 := by
      apply hmulGeneral.congr_deriv
      rw [hwcurve0]
      field_simp [hne]
      ring
    simpa only [returned, xi] using hmul'
  refine ⟨?_, ?_⟩
  · apply hreturn.congr_deriv
    funext i
    simp only [returned,
      twoRestartGeneralPureNormalReturnedWeightTangent,
      w₀, z, C₀, k, rho]
    ring
  · apply hshift.congr_deriv
    funext i
    simp only [returned,
      twoRestartGeneralPureNormalReturnedWeightTangent,
      w₀, z, C₀, k, rho]
    ring

/-- Both comparison shapes start at the incoming normalized coefficient
weight.  This is the arbitrary-restart normalization anchor used when the
weight tangent is decoded back to coefficient coordinates. -/
theorem twoRestartGeneralPureNormal_shapes_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q u : ℝ} {c₀ v : TwoRestartPhaseCoefficientState r}
    (hq : q ∈ source.parameterDomain)
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c₀.2).eval (source.germ.coreRoot q i) ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c₀.1
          (generalMonicPolynomial r c₀.2))).det ≠ 0)
    (hC : twoRestartGeneralFactorC source q c₀ ≠ 0)
    (hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c₀.1
      (generalMonicPolynomial r c₀.2)
      (twoRestartPhasePartnerPolynomial source q c₀.1
        (generalMonicPolynomial r c₀.2)) = 0)
    (hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠ c₀.1) :
    twoRestartGeneralPureNormalReturnShapeCurve source q c₀ v 0 =
        twoRestartPhaseCoefficientChartToWeight source q c₀ ∧
      twoRestartGeneralPureNormalShiftedShapeCurve
          source q u c₀ v 0 =
        twoRestartPhaseCoefficientChartToWeight source q c₀ := by
  let C₀ := twoRestartGeneralFactorC source q c₀
  have hC₀ : C₀ ≠ 0 := by simpa only [C₀] using hC
  constructor
  · funext i
    have hprod := twoRestartGeneral_fixedSheet_product_at_coreRoot
      hq hAeval hdet hC hU hroot_ne i
    simp only [twoRestartGeneralPureNormalReturnShapeCurve,
      zero_smul, add_zero]
    rw [hprod]
    field_simp [C₀, hC₀]
  · funext i
    have hne : source.germ.coreRoot q i - c₀.1 ≠ 0 :=
      sub_ne_zero.mpr (hroot_ne i)
    simp only [twoRestartGeneralPureNormalShiftedShapeCurve,
      zero_smul, add_zero, mul_zero]
    field_simp [hne]

/-- Normalizing the shifted-root comparison shape changes only the recovery
root in the coefficient chart. -/
theorem twoRestartGeneralPureNormal_normalizedShiftedShape_eq_weight
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a a' : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (hcroot : c.1 = a)
    (hraw : (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q a
        (generalMonicPolynomial r c.2) i) ≠ 0)
    (hroot_ne : ∀ i : Fin (r + 2), source.germ.coreRoot q i ≠ a) :
    let w := twoRestartPhaseCoefficientChartToWeight source q c
    let shape : CoreWeight r := fun i ↦ w i *
      ((source.germ.coreRoot q i - a') /
        (source.germ.coreRoot q i - a))
    (fun i ↦ shape i / ∑ j, shape j) =
      twoRestartPhaseCoefficientChartToWeight source q (a', c.2) := by
  dsimp only
  let A := generalMonicPolynomial r c.2
  let raw : CoreWeight r :=
    twoRestartPhaseCoefficientRawWeight source q a A
  let raw' : CoreWeight r :=
    twoRestartPhaseCoefficientRawWeight source q a' A
  let nu := twoRestartPhaseCoefficientNormalizer source q a A
  let w := twoRestartPhaseCoefficientChartToWeight source q c
  let shape : CoreWeight r := fun i ↦ w i *
    ((source.germ.coreRoot q i - a') /
      (source.germ.coreRoot q i - a))
  have hnu : nu ≠ 0 := inv_ne_zero hraw
  have hshape : shape = fun i ↦ nu * raw' i := by
    funext i
    let xi := source.germ.coreRoot q i
    have hne : xi - a ≠ 0 := sub_ne_zero.mpr (hroot_ne i)
    change twoRestartPhaseCoefficientChartToWeight source q c i *
        ((xi - a') / (xi - a)) =
      twoRestartPhaseCoefficientNormalizer source q a A *
        twoRestartPhaseCoefficientRawWeight source q a' A i
    rw [twoRestartPhaseCoefficientChartToWeight,
      twoRestartPhaseCoefficientWeight, hcroot]
    simp only [twoRestartPhaseCoefficientRawWeight]
    change nu * ((xi - a) /
        (A.eval xi * (scalarHopfDelta source.germ.coreRoot q).derivative.eval xi)) *
          ((xi - a') / (xi - a)) =
      nu * ((xi - a') /
        (A.eval xi * (scalarHopfDelta source.germ.coreRoot q).derivative.eval xi))
    field_simp [hne]
  calc
    (fun i ↦ shape i / ∑ j, shape j) =
        fun i ↦ raw' i / ∑ j, raw' j := by
      rw [hshape]
      exact normalizeFiniteRestriction_commonScale raw' hnu
    _ = twoRestartPhaseCoefficientChartToWeight source q (a', c.2) := by
      funext i
      simp only [twoRestartPhaseCoefficientChartToWeight,
        twoRestartPhaseCoefficientWeight,
        twoRestartPhaseCoefficientNormalizer, raw', A]
      rw [div_eq_inv_mul]

/-- Two successive normalized monic blocks are the single normalization of
the product multiplier.  This formulation is degree-uniform and avoids any
positivity assumption: only the two actual normalization denominators must
be nonzero. -/
theorem generalMonicSquaredWeightMap_twice_eq_normalized_productShape
    {r : ℕ} {ι : Type*} [Fintype ι]
    {lam w : ι → ℝ} {A B : ℝ[X]}
    (hA : A = canonicalMonicPolynomial r lam w)
    (hB : B = canonicalMonicPolynomial r lam
      (generalMonicSquaredWeightMap r lam w))
    (henergy : canonicalMonicEnergy r lam w ≠ 0)
    (henergyFirst : canonicalMonicEnergy r lam
      (generalMonicSquaredWeightMap r lam w) ≠ 0) :
    generalMonicSquaredWeightMap r lam
        (generalMonicSquaredWeightMap r lam w) =
      fun i ↦
        (w i * (A.eval (lam i) * B.eval (lam i)) ^ 2) /
          ∑ j, w j * (A.eval (lam j) * B.eval (lam j)) ^ 2 := by
  let first := generalMonicSquaredWeightMap r lam w
  let E := canonicalMonicEnergy r lam w
  let E' := canonicalMonicEnergy r lam first
  let shape : ι → ℝ := fun i ↦
    w i * (A.eval (lam i) * B.eval (lam i)) ^ 2
  have hE : E ≠ 0 := by simpa only [E] using henergy
  have hE' : E' ≠ 0 := by simpa only [E', first] using henergyFirst
  have hfirst (i : ι) : first i =
      w i * A.eval (lam i) ^ 2 / E := by
    simp only [first, generalMonicSquaredWeightMap, ← hA, E]
  have hshapeSum : (∑ i, shape i) = E * E' := by
    calc
      (∑ i, shape i) = E * ∑ i, first i * B.eval (lam i) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hfirst i]
        field_simp [hE]
        ring
      _ = E * E' := by
        congr 1
        unfold E' canonicalMonicEnergy
        rw [← hB]
  funext i
  change first i *
      (canonicalMonicPolynomial r lam first).eval (lam i) ^ 2 / E' =
    shape i / ∑ j, shape j
  rw [← hB]
  rw [hfirst i, hshapeSum]
  dsimp only [shape]
  field_simp [hE, hE']

set_option maxHeartbeats 8000000 in
/-- On the regular coefficient locus, the two monic blocks equal
the normalization of the displayed incoming-times-partner shape. The
auxiliary nonzero scalar is arbitrary because normalization
removes it; the pure-normal calculation later chooses the fixed-sheet
factor scalar. -/
theorem twoRestartPhase_monicSquaredWeightReturn_eq_normalized_shape
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (hq : q ∈ source.parameterDomain)
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c.2).eval (source.germ.coreRoot q i) ≠ 0)
    (hraw : (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q c.1
        (generalMonicPolynomial r c.2) i) ≠ 0)
    (hdet : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientChartToWeight source q c)).det ≠ 0)
    (hdetRaw : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhasePartnerRawWeight source q c.1
        (generalMonicPolynomial r c.2))).det ≠ 0)
    (hC : twoRestartPhaseFactorC
      (scalarHopfDelta source.germ.coreRoot q) c.1
        (generalMonicPolynomial r c.2)
        (twoRestartPhasePartnerPolynomial source q c.1
          (generalMonicPolynomial r c.2)) ≠ 0)
    (hBeval : ∀ i : Fin (r + 2),
      (twoRestartPhasePartnerPolynomial source q c.1
        (generalMonicPolynomial r c.2)).eval
          (source.germ.coreRoot q i) ≠ 0)
    (hrawNext : (∑ i : Fin (r + 2),
      twoRestartPhaseCoefficientRawWeight source q
        (twoRestartPhaseSuccessorState source q c).1
        (generalMonicPolynomial r
          (twoRestartPhaseSuccessorState source q c).2) i) ≠ 0)
    (hdetNext : (finiteMomentGram r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientChartToWeight source q
        (twoRestartPhaseSuccessorState source q c))).det ≠ 0)
    (henergy : canonicalMonicEnergy r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientChartToWeight source q c) ≠ 0)
    (henergyNext : canonicalMonicEnergy r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientChartToWeight source q
        (twoRestartPhaseSuccessorState source q c)) ≠ 0)
    {Cscale : ℝ} (hCscale : Cscale ≠ 0) :
    let w := twoRestartPhaseCoefficientChartToWeight source q c
    let A := generalMonicPolynomial r c.2
    let B := twoRestartPhasePartnerPolynomial source q c.1 A
    generalMonicSquaredWeightMap r (source.germ.coreRoot q)
        (generalMonicSquaredWeightMap r (source.germ.coreRoot q) w) =
      fun i ↦
        (w i * (A.eval (source.germ.coreRoot q i) *
          B.eval (source.germ.coreRoot q i)) ^ 2 / Cscale ^ 2) /
        ∑ j, w j * (A.eval (source.germ.coreRoot q j) *
          B.eval (source.germ.coreRoot q j)) ^ 2 / Cscale ^ 2 := by
  dsimp only
  let w := twoRestartPhaseCoefficientChartToWeight source q c
  let A := generalMonicPolynomial r c.2
  let B := twoRestartPhasePartnerPolynomial source q c.1 A
  let c' := twoRestartPhaseSuccessorState source q c
  have hA : A = canonicalMonicPolynomial r (source.germ.coreRoot q) w := by
    exact twoRestartPhaseCoefficientPolynomial_eq_canonical hq
      (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c.2)
      (by simpa only [A] using hAeval)
      (by simpa only [w, A,
        twoRestartPhaseCoefficientChartToWeight] using hdet)
  have hfirst : generalMonicSquaredWeightMap r (source.germ.coreRoot q) w =
      twoRestartPhaseCoefficientChartToWeight source q c' := by
    simpa only [w, c'] using
      twoRestartPhase_monicSquaredWeightMap_eq_successorWeight
        hq hAeval hraw hdet hdetRaw hC hBeval hrawNext
  have hB : B = canonicalMonicPolynomial r (source.germ.coreRoot q)
      (generalMonicSquaredWeightMap r (source.germ.coreRoot q) w) := by
    rw [hfirst]
    have hc'poly : generalMonicPolynomial r c'.2 = B := by
      simpa only [c', A, B] using
        twoRestartPhaseSuccessorState_polynomial source q c
    unfold twoRestartPhaseCoefficientChartToWeight
    rw [hc'poly]
    exact twoRestartPhaseCoefficientPolynomial_eq_canonical hq
      (twoRestartPhasePartnerPolynomial_isMonicOfDegree
        source q c.1 A)
      (by simpa only [A, B] using hBeval)
      (by
        rw [← hc'poly]
        simpa only [c',
          twoRestartPhaseCoefficientChartToWeight] using hdetNext)
  have henergyFirst : canonicalMonicEnergy r (source.germ.coreRoot q)
      (generalMonicSquaredWeightMap r (source.germ.coreRoot q) w) ≠ 0 := by
    rw [hfirst]
    simpa only [c'] using henergyNext
  have hproduct := generalMonicSquaredWeightMap_twice_eq_normalized_productShape
    hA hB (by simpa only [w] using henergy) henergyFirst
  let shape : Fin (r + 2) → ℝ := fun i ↦
    w i * (A.eval (source.germ.coreRoot q i) *
      B.eval (source.germ.coreRoot q i)) ^ 2
  have hscale := normalizeFiniteRestriction_commonScale shape
    (c := (Cscale ^ 2)⁻¹) (inv_ne_zero (pow_ne_zero 2 hCscale))
  rw [hproduct]
  symm
  simpa only [shape, div_eq_inv_mul, mul_comm] using hscale

end

end ProofProject
