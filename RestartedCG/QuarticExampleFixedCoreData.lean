module

public import RestartedCG.QuarticExampleFixedCoreDataStatement
public import RestartedCG.QuarticExampleCoreReturnRatio
public import RestartedCG.QuarticExampleLiteralScaling
public import RestartedCG.QuarticExampleRawAffineChart
public import RestartedCG.QuarticExampleSecondPhase
public import RestartedCG.QuarticExampleRawCoefficientFormula
public import RestartedCG.QuarticExampleSpectralDerivatives
public import ProofProject.RestartFourAffineFixedPoint

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

private theorem nodalDerivativeProduct (nodes : Fin 6 → ℝ) (i : Fin 6) :
    prescribedCoreNodalDerivative nodes i =
      ∏ j ∈ Finset.univ.erase i, (nodes i - nodes j) := by
  unfold prescribedCoreNodalDerivative Lagrange.nodal
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin 6 ↦ X - C (nodes j)) (Finset.mem_univ i)]
  simp [derivative_mul, eval_prod]

private theorem residueSlopeAndRoot (q a : ℝ) (w : Fin 8 → ℝ) (C : ℝ)
    (hn : Function.Injective (prescribedCoreNodes q)) (hC : C ≠ 0)
    (h : ∀ i, prescribedCoreResidues (q, w) i * prescribedCoreNodalDerivative (prescribedCoreNodes q) i =
      C * (prescribedCoreNodes q i - (a + 5))) :
    prescribedCoreResidueSlope (q, w) ≠ 0 ∧ prescribedCoreRecoveryRoot (q, w) = a + 5 := by
  let n := prescribedCoreNodes q
  have hsep : n 1 - n 0 ≠ 0 := sub_ne_zero.mpr (fun hne ↦ (by decide : (1 : Fin 6) ≠ 0) (hn hne))
  have hSlope : prescribedCoreResidueSlope (q, w) = C := by
    change (_ - _) / (n 1 - n 0) = C
    rw [h 1, h 0]
    field_simp [hsep] <;> ring
  refine ⟨by simpa only [hSlope] using hC, ?_⟩
  change -(_ - prescribedCoreResidueSlope (q, w) * n 0) /
    prescribedCoreResidueSlope (q, w) = a + 5
  rw [h 0, hSlope]
  field_simp [hC] <;> ring

private theorem fixedPhaseFromResidue (q a : ℝ) (w : Fin 8 → ℝ)
    (hq : q ∈ restartFourQInterval) (hn : Function.Injective (prescribedCoreNodes q))
    (he₀ : w 6 = 0) (he₁ : w 7 = 0) (hw₀ : ∀ i, 0 ≤ w i)
    (hw : ∀ i : Fin 6, 0 < w (rawCoreIndex i)) (hm : (∑ i : Fin 6, w (rawCoreIndex i)) = 1)
    (C : ℝ) (hC : C ≠ 0) (hg : prescribedCoreNodes q 0 - (a + 5) ≠ 0)
    (h : ∀ i, prescribedCoreResidues (q, w) i * prescribedCoreNodalDerivative (prescribedCoreNodes q) i =
      C * (prescribedCoreNodes q i - (a + 5))) :
    PrescribedFixedCorePhase q a w := by
  obtain ⟨hSlope, hRec⟩ := residueSlopeAndRoot q a w C hn hC h
  let select : Fin 4 → Fin 8 := rawCoreIndex ∘ Fin.castAdd 2
  let nodes := fun i ↦ prescribedParametricNode i q
  have hn0 (i : Fin 8) : 0 < nodes i := zero_lt_one.trans (prescribedSpectralDerivativeBounds q hq i).1.1
  have hselect : Function.Injective (nodes ∘ select) := hn.comp (Fin.castAdd_injective 4 2)
  have hdet : (prescribedJointGram (q, w)).det ≠ 0 := by
    rw [prescribedJointGram_eq_raw]
    exact finiteMomentGram_det_ne_zero_of_positive_subsystem nodes (fun i ↦ w i * nodes i) select
      hselect (fun i ↦ mul_nonneg (hw₀ i) (hn0 i).le) (fun i ↦ mul_pos (hw _) (hn0 _))
  have hp₀ : prescribedJointResidualFactor 0 (q, w) ≠ 0 := by
    intro hz
    have hh := h 0
    change (w 0 * prescribedJointResidualFactor 0 (q, w)) * _ =
      C * (prescribedCoreNodes q 0 - (a + 5)) at hh
    rw [hz, mul_zero, zero_mul] at hh
    exact (mul_ne_zero hC hg) hh.symm
  have hZ : 0 < prescribedJointRawNormalization (q, w) := by
    let N := fun i ↦ prescribedJointRawNumerator i (q, w)
    have hn (i : Fin 8) : 0 ≤ N i := mul_nonneg (hw₀ i) (sq_nonneg _)
    apply lt_of_lt_of_le _ (Finset.single_le_sum (fun i _ ↦ hn i) (Finset.mem_univ (0 : Fin 8)))
    exact mul_pos (hw 0) (sq_pos_of_ne_zero hp₀)
  exact ⟨he₀, he₁, hdet, hZ.ne', hSlope, hRec, hm⟩

set_option maxHeartbeats 1000000 in
theorem prescribedFixedCoreData : PrescribedFixedCoreData := by
  intro α c v qStar omega d hd q hq a ha wP wQ
  let centered := restartFourCoreRoot d q
  let n := prescribedCoreNodes q
  have hξ := (restartFourDataOf_coreRoot_strictMono α c v qStar omega hq).injective
  have hnode (i : Fin 6) : n i = centered i + 5 := by fin_cases i <;> rfl
  have hn : Function.Injective n := by
    intro i j h
    rw [hnode i, hnode j] at h
    exact hξ (add_right_cancel h)
  have hΔ (i : Fin 6) : prescribedCoreNodalDerivative n i = (restartFourDelta d q).derivative.eval (centered i) := by
    rw [nodalDerivativeProduct]
    have he : (restartFourDelta d q).derivative.eval (centered i) =
        prescribedCoreNodalDerivative centered i := by
      simp [prescribedCoreNodalDerivative, Lagrange.nodal, restartFourDelta, centered]
    rw [he, nodalDerivativeProduct]
    apply Finset.prod_congr rfl
    intro j _
    rw [hnode i, hnode j]
    ring
  have hΔ₀ (i : Fin 6) : (restartFourDelta d q).derivative.eval (centered i) ≠ 0 :=
    restartFourDelta_derivative_coreRoot_ne_zero hξ i
  have hsmall : supplementDyadic (-24) < (1 / 4 : ℝ) := by norm_num [supplementDyadic]
  have hgap (i : Fin 6) : n i - (a + 5) ≠ 0 := by
    intro hz
    have he : centered i = a := by
      rw [hnode] at hz
      linarith only [hz]
    have hg := prescribedCoreAlphaGap hd hq i
    change 1 / 4 < |centered i - α q| at hg
    rw [he] at hg
    exact (not_lt_of_ge (ha.trans hsmall.le)) hg
  obtain ⟨hP, hQ, hStepP, hStepQ⟩ := prescribedLiteralFixedSheet α c v qStar omega hd q hq a ha
  have hF := restartFourDataOf_Fminus_eq_H_mul_Delta α c v qStar omega hq
  have hProduct (i : Fin 6) : restartFourP.eval (centered i) * (restartFourQ q).eval (centered i) = restartFourC :=
    restartFour_coreRoot_product_eq_C hF i
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hPzero : restartFourP.eval (-5) ≠ 0 := by
    norm_num [restartFourP, restartFourPRoot, Fin.prod_univ_succ, eval_prod]
  have hQzero : (restartFourQ q).eval (-5) ≠ 0 := by
    have hq' := hq.1
    change -1851888497035 / 1000000000000 ≤ q at hq'
    have hneq : (-5 : ℝ) - q ≠ 0 := by intro hz; linarith
    simp only [restartFourQ, eval_mul, eval_sub, eval_X, eval_C, eval_prod, ne_eq, mul_eq_zero, not_or]
    refine ⟨hneq, ?_⟩
    norm_num [restartFourQFixedRoot, Fin.prod_univ_succ]
  have hIndex (i : Fin 6) : restartFourSelectedSpectrum d q (rawCoreIndex i) = centered i := by fin_cases i <;> rfl
  have hwp (i : Fin 6) : wP (rawCoreIndex i) = restartFourWeightP d q a i := by fin_cases i <;> rfl
  have hwq (i : Fin 6) : wQ (rawCoreIndex i) = restartFourWeightQ d q a i := by fin_cases i <;> rfl
  have hFitP (i : Fin 6) : prescribedCoreResidues (q, wP) i * prescribedCoreNodalDerivative n i =
      ((restartFourP.eval (-5))⁻¹ * restartFourC) * (n i - (a + 5)) := by
    change wP (rawCoreIndex i) * prescribedJointResidualFactor (rawCoreIndex i) (q, wP) * _ = _
    rw [hP, hIndex, hwp, hΔ, hnode]
    change (centered i - a) * (restartFourQ q).eval (centered i) / (restartFourDelta d q).derivative.eval (centered i) *
      ((restartFourP.eval (-5))⁻¹ * restartFourP.eval (centered i)) *
      (restartFourDelta d q).derivative.eval (centered i) = _
    calc
      _ = ((restartFourP.eval (-5))⁻¹ * (restartFourP.eval (centered i) * (restartFourQ q).eval (centered i))) *
          (centered i + 5 - (a + 5)) := by field_simp [hΔ₀ i]; ring
      _ = _ := by rw [hProduct i]
  have hFitQ (i : Fin 6) : prescribedCoreResidues (q, wQ) i * prescribedCoreNodalDerivative n i =
      (((restartFourQ q).eval (-5))⁻¹ * restartFourC) * (n i - (a + 5)) := by
    change wQ (rawCoreIndex i) * prescribedJointResidualFactor (rawCoreIndex i) (q, wQ) * _ = _
    rw [hQ, hIndex, hwq, hΔ, hnode]
    change (centered i - a) * restartFourP.eval (centered i) / (restartFourDelta d q).derivative.eval (centered i) *
      (((restartFourQ q).eval (-5))⁻¹ * (restartFourQ q).eval (centered i)) *
      (restartFourDelta d q).derivative.eval (centered i) = _
    calc
      _ = (((restartFourQ q).eval (-5))⁻¹ * (restartFourP.eval (centered i) * (restartFourQ q).eval (centered i))) *
          (centered i + 5 - (a + 5)) := by field_simp [hΔ₀ i]; ring
      _ = _ := by rw [hProduct i]
  have hδ : 0 < supplementDyadic (-20) := zpow_pos (by norm_num) _
  have hPp (i : Fin 6) : 0 < wP (rawCoreIndex i) := by
    rw [hwp]
    exact hδ.trans (prescribedCoreWeightMargin d hd q hq a ha i)
  have hQp (i : Fin 6) : 0 < wQ (rawCoreIndex i) := by
    rw [hwq]
    exact hδ.trans (prescribedSecondCoreWeightMargin d hd q hq a ha i)
  have hPn (i : Fin 8) : 0 ≤ wP i := by
    fin_cases i
    · exact (hPp 0).le
    · exact (hPp 1).le
    · exact (hPp 2).le
    · exact (hPp 3).le
    · exact (hPp 4).le
    · exact (hPp 5).le
    · exact le_rfl
    · exact le_rfl
  have hQn (i : Fin 8) : 0 ≤ wQ i := by
    fin_cases i
    · exact (hQp 0).le
    · exact (hQp 1).le
    · exact (hQp 2).le
    · exact (hQp 3).le
    · exact (hQp 4).le
    · exact (hQp 5).le
    · exact le_rfl
    · exact le_rfl
  have hmP : (∑ i : Fin 6, wP (rawCoreIndex i)) = 1 := by
    simp only [hwp]
    exact restartFourWeightP_sum_eq_one hξ
  have hmQ : (∑ i : Fin 6, wQ (rawCoreIndex i)) = 1 := by
    simp only [hwq]
    exact restartFourWeightQ_sum_eq_one hξ
  have hrP := fixedPhaseFromResidue q a wP hq hn rfl rfl hPn hPp hmP _
    (mul_ne_zero (inv_ne_zero hPzero) hC) (hgap 0) hFitP
  have hrQ := fixedPhaseFromResidue q a wQ hq hn rfl rfl hQn hQp hmQ _
    (mul_ne_zero (inv_ne_zero hQzero) hC) (hgap 0) hFitQ
  have hsum : (∑ i : Fin 6, wP (rawCoreIndex i) / (n i - (a + 5))) = 0 := by
    have h := sum_eval_div_nodal_derivative_eq_zero centered hξ
      (show (restartFourQ q).natDegree < 5 from (restartFourQ_isMonicOfDegree q).natDegree_eq ▸ by decide)
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hnode, hwp]
    have hx : centered i - a ≠ 0 := by
      have h' := hgap i
      rw [hnode] at h'
      simpa only [add_sub_add_right_eq_sub] using h'
    change ((centered i - a) * (restartFourQ q).eval (centered i) / (restartFourDelta d q).derivative.eval (centered i)) /
      (centered i + 5 - (a + 5)) = (restartFourQ q).eval (centered i) / _
    rw [add_sub_add_right_eq_sub]
    have he : (Lagrange.nodal Finset.univ centered).derivative.eval (centered i) =
        (restartFourDelta d q).derivative.eval (centered i) := by
      simp only [Lagrange.nodal, restartFourDelta, centered]
    rw [he, mul_div_assoc, mul_div_cancel_left₀ _ hx]
  have hstep : prescribedJointRawStep (q, wP) = (q, wQ) := Prod.ext rfl hStepP
  have hstep' : prescribedJointRawStep (q, wQ) = (q, wP) := Prod.ext rfl hStepQ
  have hback : prescribedJointRawReturn (q, wP) = (q, wP) := by
    unfold prescribedJointRawReturn
    rw [hstep, hstep']
  have hY : prescribedCoreReturnRatioScale (q, wP) = 1 := by
    have hratio := prescribedCoreReturnAffineRatio (q, wP) hn
      hrP.exteriorFirstZero hrP.exteriorSecondZero hrP.gramNonzero
      (by rw [hstep]; exact hrQ.gramNonzero) hrP.normalizationNonzero
      (by rw [hstep]; exact hrQ.normalizationNonzero) hrP.slopeNonzero
      (by rw [hstep]; exact hrQ.slopeNonzero) (fun i ↦ by rw [hrP.recovery]; exact hgap i) 0
    rw [hback, hstep, hrP.recovery, hrQ.recovery, div_self (hgap 0), one_pow, mul_one] at hratio
    exact mul_left_cancel₀ (hPp 0).ne' (by simpa only [mul_one] using hratio.symm)
  exact ⟨hn, hrP, hrQ, hgap, hsum, hY⟩

end ForsytheCG