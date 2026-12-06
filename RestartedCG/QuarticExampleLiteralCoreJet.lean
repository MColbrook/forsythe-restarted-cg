module

public import RestartedCG.QuarticExampleLiteralCoreJetStatement
public import RestartedCG.QuarticExampleFixedCoreData
public import RestartedCG.QuarticExampleCoreReturnRatio
public import RestartedCG.QuarticExampleCoreRatioAnalytic
public import RestartedCG.QuarticExampleAffineRatioJet
public import RestartedCG.QuarticExampleRawAffineChart
public import RestartedCG.QuarticExampleConjugatedReturn
public import RestartedCG.QuarticExampleLeadingFieldJetStatement

@[expose] public section


open Filter
open scoped BigOperators Topology ContDiff

namespace ForsytheCG

open ProofProject Polynomial

private theorem coreMassFromFull (w : Fin 8 → ℝ) (h₀ : w 6 = 0) (h₁ : w 7 = 0)
    (h : (∑ i, w i) = 1) : (∑ i : Fin 6, w (rawCoreIndex i)) = 1 := by
  change (∑ i : Fin (6 + 2), w i) = 1 at h
  rw [Fin.sum_univ_add (fun i : Fin (6 + 2) ↦ w i)] at h
  have hz (i : Fin 2) : w (Fin.natAdd 6 i) = 0 := by
    fin_cases i
    · exact h₀
    · exact h₁
  simp only [hz, Finset.sum_const_zero, add_zero] at h
  exact h

private theorem restartMassOne (x : ℝ × (Fin 8 → ℝ))
    (hZ : prescribedJointRawNormalization x ≠ 0) : (∑ i, prescribedJointRawRestart x i) = 1 := by
  unfold prescribedJointRawRestart
  rw [← Finset.sum_div]
  exact div_self hZ

private theorem restartExteriorZero (x : ℝ × (Fin 8 → ℝ)) (i : Fin 8) (hi : x.2 i = 0) :
    prescribedJointRawRestart x i = 0 := by
  unfold prescribedJointRawRestart prescribedJointRawNumerator
  rw [hi, zero_mul, zero_div]

private theorem coreWeightDerivative (d : RestartFourAlgebraicData) (q a : ℝ) (i : Fin 6) :
    HasDerivAt (fun a' ↦ restartFourWeightP d q a' i) (prescribedCoreWeightSlope d i q) a := by
  let ξ := restartFourCoreRoot d q i
  let P := (restartFourQ q).eval ξ
  let D := (restartFourDelta d q).derivative.eval ξ
  have h := (((hasDerivAt_const a ξ).sub (hasDerivAt_id a)).mul_const P).div_const D
  change HasDerivAt (fun y ↦ (ξ - y) * P / D) (-P / D) a
  simpa [id] using h

set_option maxHeartbeats 1500000 in
theorem prescribedLiteralCoreFirstJet : PrescribedLiteralCoreFirstJet := by
  intro α c v qStar omega d hd q hq a ha V i
  let wP := restartFourEmbeddedWeightP d q a
  let wQ := restartFourEmbeddedWeightQ d q a
  let x₀ := (q, prescribedRawSheet a)
  let vec := prescribedCoreDirection V
  let dir (t : ℝ) : ℝ × (Fin 7 → ℝ) := x₀ + t • vec
  let x (t : ℝ) := (q, prescribedRawWeights d q a (fun j ↦ t * V j) 0)
  let y := prescribedJointRawStep ∘ x
  let z := prescribedJointRawStep ∘ y
  obtain ⟨hn, hP, hQ, hgap, hcancel, hK⟩ := prescribedFixedCoreData α c v qStar omega hd q hq a ha
  obtain ⟨_, _, hstepP, hstepQ⟩ := prescribedLiteralFixedSheet α c v qStar omega hd q hq a ha
  have hxt (t : ℝ) : prescribedJointChartInv d (dir t) = x t := by
    apply Prod.ext
    · change q + t * 0 = q
      ring
    · funext j
      fin_cases j <;>
        simp [dir, vec, x₀, x, prescribedCoreDirection, prescribedJointChartInv, prescribedRawChartInv,
          prescribedRawSheet, prescribedRawWeights, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
          Pi.add_apply, Pi.smul_apply]
  have hx₀ : x 0 = (q, wP) := by
    apply Prod.ext
    · rfl
    · funext j
      fin_cases j <;> simp [x, wP, restartFourEmbeddedWeightP, prescribedRawWeights]
  have hy₀ : y 0 = (q, wQ) := by
    change prescribedJointRawStep (x 0) = _
    rw [hx₀]
    exact Prod.ext rfl hstepP
  have hz₀ : z 0 = (q, wP) := by
    change prescribedJointRawStep (y 0) = _
    rw [hy₀]
    exact Prod.ext rfl hstepQ
  have hxa : AnalyticAt ℝ x 0 := by
    apply analyticAt_const.prod
    apply AnalyticAt.pi
    intro j
    have hc (i : Fin 4) : AnalyticAt ℝ (fun t : ℝ ↦ t * V i) 0 := analyticAt_id.mul analyticAt_const
    fin_cases j
    · exact analyticAt_const
    · exact analyticAt_const.add (hc 0)
    · exact analyticAt_const.add (hc 1)
    · exact analyticAt_const.add (hc 2)
    · exact analyticAt_const.add (hc 3)
    · have hc₀ : AnalyticAt ℝ (fun _ : ℝ ↦ restartFourWeightP d q a 5) 0 := analyticAt_const
      have hh := (((hc₀.sub (hc 0)).sub (hc 1)).sub (hc 2)).sub (hc 3)
      have he : (fun t ↦ prescribedRawWeights d q a (fun j ↦ t * V j) 0 (5 : Fin 8)) =
          (((((fun _ : ℝ ↦ restartFourWeightP d q a 5) - fun t ↦ t * V 0) -
            fun t ↦ t * V 1) - fun t ↦ t * V 2) - fun t ↦ t * V 3) := by
        funext t
        simp [prescribedRawWeights, Pi.sub_apply]
        <;> ring
      change AnalyticAt ℝ (fun t ↦ prescribedRawWeights d q a (fun j ↦ t * V j) 0 (5 : Fin 8)) 0
      rw [he]
      exact hh
    · exact analyticAt_const
    · exact analyticAt_const
  have hya : AnalyticAt ℝ y 0 :=
    (prescribedAnalyticRawRestart q hq wP hP.gramNonzero hP.normalizationNonzero).comp_of_eq hxa hx₀
  have hza : AnalyticAt ℝ z 0 :=
    (prescribedAnalyticRawRestart q hq wQ hQ.gramNonzero hQ.normalizationNonzero).comp_of_eq hya hy₀
  let r := prescribedCoreRecoveryRoot ∘ x
  let s := prescribedCoreRecoveryRoot ∘ y
  let K := prescribedCoreReturnRatioScale ∘ x
  have hr := (prescribedCoreRecoveryRootAnalyticAt q hq wP hP.gramNonzero hn hP.slopeNonzero).comp_of_eq hxa hx₀
  have hs := (prescribedCoreRecoveryRootAnalyticAt q hq wQ hQ.gramNonzero hn hQ.slopeNonzero).comp_of_eq hya hy₀
  have hK' : AnalyticAt ℝ K 0 := by
    have he : prescribedJointRawStep (q, wP) = (q, wQ) := Prod.ext rfl hstepP
    exact (prescribedCoreReturnRatioScaleAnalyticAt q hq wP hP.gramNonzero hP.normalizationNonzero hn
      hP.slopeNonzero (by rw [he]; exact hQ.gramNonzero)
      (by rw [he]; exact hQ.normalizationNonzero)).comp_of_eq hxa hx₀
  have hr₀ : r 0 = a + 5 := by change prescribedCoreRecoveryRoot (x 0) = _; rw [hx₀, hP.recovery]
  have hs₀ : s 0 = a + 5 := by change prescribedCoreRecoveryRoot (y 0) = _; rw [hy₀, hQ.recovery]
  have hK₀ : K 0 = 1 := by change prescribedCoreReturnRatioScale (x 0) = _; rw [hx₀]; exact hK
  have hdetX := ((prescribedJointGramDetAnalyticAt q hq wP).comp_of_eq hxa hx₀).continuousAt.eventually_ne
    (by change (prescribedJointGram (x 0)).det ≠ 0; rw [hx₀]; exact hP.gramNonzero)
  have hdetY := ((prescribedJointGramDetAnalyticAt q hq wQ).comp_of_eq hya hy₀).continuousAt.eventually_ne
    (by change (prescribedJointGram (y 0)).det ≠ 0; rw [hy₀]; exact hQ.gramNonzero)
  have hZX := ((prescribedJointNormalizationAnalyticAt q hq wP hP.gramNonzero).comp_of_eq hxa hx₀).continuousAt.eventually_ne
    (by change prescribedJointRawNormalization (x 0) ≠ 0; rw [hx₀]; exact hP.normalizationNonzero)
  have hZY := ((prescribedJointNormalizationAnalyticAt q hq wQ hQ.gramNonzero).comp_of_eq hya hy₀).continuousAt.eventually_ne
    (by change prescribedJointRawNormalization (y 0) ≠ 0; rw [hy₀]; exact hQ.normalizationNonzero)
  have hSX := ((prescribedCoreResidueSlopeAnalyticAt q hq wP hP.gramNonzero hn).comp_of_eq hxa hx₀).continuousAt.eventually_ne
    (by change prescribedCoreResidueSlope (x 0) ≠ 0; rw [hx₀]; exact hP.slopeNonzero)
  have hSY := ((prescribedCoreResidueSlopeAnalyticAt q hq wQ hQ.gramNonzero hn).comp_of_eq hya hy₀).continuousAt.eventually_ne
    (by change prescribedCoreResidueSlope (y 0) ≠ 0; rw [hy₀]; exact hQ.slopeNonzero)
  have hGaps : ∀ᶠ t in 𝓝 0, ∀ j, prescribedCoreNodes q j - r t ≠ 0 := by
    rw [Filter.eventually_all]
    intro j
    exact (continuousAt_const.sub hr.continuousAt).eventually_ne (by change prescribedCoreNodes q j - r 0 ≠ 0; rw [hr₀]; exact hgap j)
  let w (t : ℝ) (j : Fin 6) := (x t).2 (rawCoreIndex j)
  let W (t : ℝ) (j : Fin 6) := (z t).2 (rawCoreIndex j)
  have hratio : ∀ᶠ t in 𝓝 0, ∀ j, W t j = w t j * K t *
      ((prescribedCoreNodes q j - s t) / (prescribedCoreNodes q j - r t)) ^ 2 := by
    filter_upwards [hdetX, hdetY, hZX, hZY, hSX, hSY, hGaps] with t hdt hdt' hZ hZ' hS hS' hg
    exact prescribedCoreReturnAffineRatio (x t) hn rfl rfl hdt hdt' hZ hZ' hS hS' hg
  have hMass : ∀ᶠ t in 𝓝 0, (∑ j, W t j) = ∑ j, w t j := by
    filter_upwards [hZY] with t hZ
    have he₀ : (z t).2 6 = 0 :=
      restartExteriorZero (y t) 6 (restartExteriorZero (x t) 6 rfl)
    have he₁ : (z t).2 7 = 0 :=
      restartExteriorZero (y t) 7 (restartExteriorZero (x t) 7 rfl)
    rw [coreMassFromFull (z t).2 he₀ he₁ (restartMassOne (y t) hZ)]
    symm
    apply coreMassFromFull (x t).2 rfl rfl
    have h := (prescribedRawAffineChart α c v qStar omega q hq).2.1 (dir t).2
    have hp : (dir t).1 = q := by simp [dir, x₀, vec, prescribedCoreDirection, Prod.smul_mk, Prod.mk_add_mk]
    have hc := congrArg Prod.snd (hxt t)
    change prescribedRawChartInv d (dir t).1 (dir t).2 = (x t).2 at hc
    rw [hp] at hc
    rw [hc]
      at h
    exact h
  have hWa (j : Fin 6) : AnalyticAt ℝ (fun t ↦ W t j) 0 := by
    let L : (Fin 8 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (rawCoreIndex j)
    exact (L.analyticAt _).comp (analyticAt_snd.comp hza)
  have hwa (j : Fin 6) : AnalyticAt ℝ (fun t ↦ w t j) 0 := by
    let L : (Fin 8 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (rawCoreIndex j)
    exact (L.analyticAt _).comp (analyticAt_snd.comp hxa)
  let dw := fun j ↦ deriv (fun t ↦ w t j) 0
  let dW := fun j ↦ deriv (fun t ↦ W t j) 0
  have hWder (j : Fin 6) : HasDerivAt (fun t ↦ W t j) (dW j) 0 := (hWa j).differentiableAt.hasDerivAt
  have hwder (j : Fin 6) : HasDerivAt (fun t ↦ w t j) (dw j) 0 := (hwa j).differentiableAt.hasDerivAt
  have hW₀ : ∀ j, W 0 j = wP (rawCoreIndex j) := fun j ↦ congrArg (fun y ↦ y.2 (rawCoreIndex j)) hz₀
  have hw₀ : ∀ j, w 0 j = wP (rawCoreIndex j) := fun j ↦ congrArg (fun y ↦ y.2 (rawCoreIndex j)) hx₀
  obtain ⟨η, hη⟩ := prescribedAffineRatioFirstJet (prescribedCoreNodes q) (a + 5) w W r s K dw dW
    (deriv r 0) (deriv s 0) (deriv K 0) hgap hwder hWder hr.differentiableAt.hasDerivAt
    hs.differentiableAt.hasDerivAt hK'.differentiableAt.hasDerivAt hr₀ hs₀ hK₀
    (by simp only [hw₀]; exact hP.coreMass) (by simpa only [hw₀] using hcancel) hMass hratio
  have hslope (j : Fin 6) :
      -w 0 j / (prescribedCoreNodes q j - (a + 5)) = prescribedCoreWeightSlope d j q := by
    have hn' : prescribedCoreNodes q j = restartFourCoreRoot d q j + 5 := by fin_cases j <;> rfl
    have hW' : wP (rawCoreIndex j) = restartFourWeightP d q a j := by fin_cases j <;> rfl
    rw [hw₀, hW', hn', add_sub_add_right_eq_sub]
    have hGap' := hgap j
    rw [hn', add_sub_add_right_eq_sub] at hGap'
    unfold restartFourWeightP prescribedCoreWeightSlope
    field_simp [hGap'] <;> ring
  have hη' (j : Fin 6) : dW j = dw j + η * prescribedCoreWeightSlope d j q := by
    rw [hη j, hslope j]
  have hdw₀ : dw 0 = 0 := by
    have hh : HasDerivAt (fun t ↦ w t 0) 0 0 :=
      hasDerivAt_const (0 : ℝ) (restartFourWeightP d q a 0)
    exact (hwder 0).unique hh
  let R (t : ℝ) := (((z t).2 0) - restartFourWeightP d q 0 0) / prescribedChartSlopeValue d q
  have hSlope : prescribedCoreWeightSlope d 0 q = prescribedChartSlopeValue d q := rfl
  have hSlopeNZ : prescribedChartSlopeValue d q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 16).trans (prescribedRawAffineChart α c v qStar omega q hq).1).ne'
  have hR : HasDerivAt R η 0 := by
    have hh := ((hWder 0).sub_const (restartFourWeightP d q 0 0)).div_const (prescribedChartSlopeValue d q)
    change HasDerivAt R _ _ at hh
    apply hh.congr_deriv
    rw [hη', hdw₀, zero_add, hSlope, mul_div_cancel_right₀ _ hSlopeNZ]
  have hChart : prescribedJointChart d (q, wP) = (q, prescribedRawSheet a) := by
    have hinv : prescribedRawChartInv d q (prescribedRawSheet a) = wP := by
      funext j
      fin_cases j <;> simp [prescribedRawChartInv, prescribedRawWeights, prescribedRawSheet, x, wP,
        restartFourEmbeddedWeightP]
    change (q, prescribedRawChart d q wP) = _
    rw [← hinv, (prescribedRawAffineChart α c v qStar omega q hq).2.2.1]
  have hR₀ : R 0 = a := by
    change ((z 0).2 0 - restartFourWeightP d q 0 0) / prescribedChartSlopeValue d q = _
    rw [hz₀]
    exact congrArg (fun x ↦ x.2 0) hChart
  let j : Fin 6 := i.succ.castAdd 1
  have hdw : dw j = V i := by
    have hh : HasDerivAt (fun t ↦ w t j) (V i) 0 := by
      have h := (hasDerivAt_id (x := (0 : ℝ))).mul_const (V i) |>.const_add (restartFourWeightP d q a j)
      have hf : (fun t ↦ w t j) = fun t ↦ restartFourWeightP d q a j + t * V i := by
        funext t
        fin_cases i <;> rfl
      rw [hf]
      simpa only [id_eq, one_mul] using h
    exact (hwder j).unique hh
  have hWeight := (coreWeightDerivative d q a j).comp_of_eq 0 hR hR₀.symm
  have hNorm : HasDerivAt
      (fun t ↦ W t j - restartFourWeightP d q (R t) j) (V i) 0 := by
    apply ((hWder j).sub hWeight).congr_deriv
    rw [hη', hdw]
    ring
  have hCurve : HasDerivAt dir vec 0 := by
    simpa only [dir, id_eq, one_smul] using ((hasDerivAt_id (x := (0 : ℝ))).smul_const vec).const_add x₀
  have hF := (prescribedConjugatedReturnDerivativeBounds α c v qStar omega hd q hq
    (prescribedRawSheet a) ha (by
      have he : (![0, 0, 0, 0] : Fin 4 → ℝ) = 0 := by funext j; fin_cases j <;> rfl
      change ‖(![0, 0, 0, 0] : Fin 4 → ℝ)‖ + |(0 : ℝ)| + |(0 : ℝ)| ≤ _
      rw [he, norm_zero, abs_zero, add_zero, add_zero]
      exact (zpow_pos (by norm_num) _).le)).1.differentiableAt (by norm_num) |>.hasFDerivAt
  have hg := hF.comp_hasDerivAt_of_eq 0 hCurve (by simp [dir, x₀])
  let L := prescribedChartCoordinate (prescribedCoreNormalChartIndex i)
  have hCoord := L.hasFDerivAt.comp_hasDerivAt 0 hg
  have he (t : ℝ) :
      L (prescribedConjugatedReturn d (dir t)) =
        W t j - restartFourWeightP d q (R t) j := by
    change (prescribedJointChart d (prescribedJointRawReturn (prescribedJointChartInv d (dir t)))).2
        (prescribedCoreNormalChartIndex i) = _
    rw [hxt t]
    fin_cases i <;> rfl
  have hCoord' := hCoord.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t ↦ (he t).symm))
  exact hCoord'.unique hNorm

end ForsytheCG