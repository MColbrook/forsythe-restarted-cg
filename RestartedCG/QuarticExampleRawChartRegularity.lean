module

public import RestartedCG.QuarticExampleRawChartRegularityStatement
public import RestartedCG.QuarticExampleLiteralFixedSheet
public import RestartedCG.QuarticExampleNearFixedSheet
public import RestartedCG.QuarticExampleRawFactors
public import RestartedCG.QuarticExampleRawDisplacement
public import RestartedCG.QuarticExampleTwoRestartJet
public import RestartedCG.QuarticExampleSecondPhase

@[expose] public section


open scoped BigOperators ContDiff

namespace ForsytheCG

open ProofProject Polynomial

theorem prescribedParametricNodeBoxes (q : ℝ) (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    prescribedParametricNode i q - 5 ∈ prescribedSelectedBox i := by
  have hM (j : Fin 8) : restartFourMinusRootBranch q j ∈ prescribedMinusBox j := by
    have h := (restartFourMinusRootBranch_spec hq j).1
    have h₀ : prescribedMinusLower j ≤ restartFourMinusRootLower j := by
      fin_cases j <;> norm_num [prescribedMinusLower, restartFourMinusRootLower]
    have h₁ : restartFourMinusRootUpper j ≤ prescribedMinusUpper j := by
      fin_cases j <;> norm_num [prescribedMinusUpper, restartFourMinusRootUpper]
    exact ⟨h₀.trans h.1.le, h.2.le.trans h₁⟩
  have hP (j : Fin 8) : restartFourPlusRootBranch q j ∈ prescribedPlusBox j := by
    have h := (restartFourPlusRootBranch_spec hq j).1
    have h₀ : prescribedPlusLower j ≤ restartFourPlusRootLower j := by
      fin_cases j <;> norm_num [prescribedPlusLower, restartFourPlusRootLower]
    have h₁ : restartFourPlusRootUpper j ≤ prescribedPlusUpper j := by
      fin_cases j <;> norm_num [prescribedPlusUpper, restartFourPlusRootUpper]
    exact ⟨h₀.trans h.1.le, h.2.le.trans h₁⟩
  simp only [prescribedParametricNode, add_sub_cancel_right, prescribedSelectedBox,
    prescribedSelectedLower, prescribedSelectedUpper]
  split
  · simpa [prescribedMinusBox, *] using hM (prescribedSelectedIndex i)
  · simpa [prescribedPlusBox, *] using hP (prescribedSelectedIndex i)

private theorem fixedNormalization (q : ℝ) (w : Fin 8 → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hw₀ : supplementDyadic (-20) < w 0) (hw₁ : supplementDyadic (-20) < w 1)
    (h : ∀ i, supplementDyadic (-30) < |prescribedJointResidualFactor i (q, w)|) :
    supplementDyadic (-79) < prescribedJointRawNormalization (q, w) := by
  let N := fun i ↦ prescribedJointRawNumerator i (q, w)
  have hn (i : Fin 8) : 0 ≤ N i := mul_nonneg (hw i) (sq_nonneg _)
  have hterm (i : Fin 8) (hi : supplementDyadic (-20) < w i) :
      supplementDyadic (-80) < N i := by
    have hδ (a : ℤ) : 0 < supplementDyadic a := zpow_pos (by norm_num) _
    have hh := pow_lt_pow_left₀ (h i) (hδ (-30)).le (by decide : 2 ≠ 0)
    rw [sq_abs] at hh
    calc
      _ = supplementDyadic (-20) * supplementDyadic (-30) ^ 2 := by norm_num [supplementDyadic]
      _ < w i * prescribedJointResidualFactor i (q, w) ^ 2 :=
        mul_lt_mul hi hh.le (pow_pos (hδ _) _) (hw i)
      _ = _ := rfl
  calc
    supplementDyadic (-79) = supplementDyadic (-80) + supplementDyadic (-80) := by norm_num [supplementDyadic]
    _ < N 0 + N 1 := add_lt_add (hterm 0 hw₀) (hterm 1 hw₁)
    _ = ∑ i ∈ ({0, 1} : Finset (Fin 8)), N i := by simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ hn i)

set_option maxHeartbeats 1000000 in
theorem prescribedRawChartPhaseData : PrescribedRawChartPhaseData := by
  intro α c v qStar omega d hd q hq a ζ E ha hδ x y
  let wP := restartFourEmbeddedWeightP d q a
  let wQ := restartFourEmbeddedWeightQ d q a
  let n := fun i ↦ prescribedParametricNode i q
  let centered := restartFourSelectedSpectrum d q
  let select : Fin 4 → Fin 8 := Fin.castAdd 4
  obtain ⟨hfacP, hfacQ, hstepP, hstepQ⟩ := prescribedLiteralFixedSheet α c v qStar omega hd q hq a ha
  have hP := prescribedCoreWeightMargin d hd q hq a ha
  have hQ := prescribedSecondCoreWeightMargin d hd q hq a ha
  have hδ₀ : 0 < supplementDyadic (-20) := zpow_pos (by norm_num) _
  have hwP (i : Fin 8) : 0 ≤ wP i := by
    fin_cases i <;> simp [wP, restartFourEmbeddedWeightP] <;>
      first | exact (hδ₀.trans (hP 0)).le | exact (hδ₀.trans (hP 1)).le |
        exact (hδ₀.trans (hP 2)).le | exact (hδ₀.trans (hP 3)).le |
        exact (hδ₀.trans (hP 4)).le | exact (hδ₀.trans (hP 5)).le
  have hwQ (i : Fin 8) : 0 ≤ wQ i := by
    fin_cases i <;> simp [wQ, restartFourEmbeddedWeightQ] <;>
      first | exact (hδ₀.trans (hQ 0)).le | exact (hδ₀.trans (hQ 1)).le |
        exact (hδ₀.trans (hQ 2)).le | exact (hδ₀.trans (hQ 3)).le |
        exact (hδ₀.trans (hQ 4)).le | exact (hδ₀.trans (hQ 5)).le
  have hc := (restartFourDataOf_coreRoot_strictMono α c v qStar omega hq).injective
  have hmassP : ∑ i, wP i = 1 := by
    simpa [wP, restartFourEmbeddedWeightP, Fin.sum_univ_succ] using restartFourWeightP_sum_eq_one (a := a) hc
  have hmassQ : ∑ i, wQ i = 1 := by
    simpa [wQ, restartFourEmbeddedWeightQ, Fin.sum_univ_succ] using restartFourWeightQ_sum_eq_one (a := a) hc
  have hcut : supplementDyadic (-21) ≤ supplementDyadic (-20) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hselectP (i : Fin 4) : supplementDyadic (-21) ≤ wP (select i) := by
    fin_cases i <;> simp [select, wP, restartFourEmbeddedWeightP] <;>
      first | exact hcut.trans (hP 0).le | exact hcut.trans (hP 1).le |
        exact hcut.trans (hP 2).le | exact hcut.trans (hP 3).le
  have hselectQ (i : Fin 4) : supplementDyadic (-21) ≤ wQ (select i) := by
    fin_cases i <;> simp [select, wQ, restartFourEmbeddedWeightQ] <;>
      first | exact hcut.trans (hQ 0).le | exact hcut.trans (hQ 1).le |
        exact hcut.trans (hQ 2).le | exact hcut.trans (hQ 3).le
  have hsel : select = rawCoreIndex ∘ Fin.castAdd 2 := by funext i; fin_cases i <;> rfl
  have hgap (i j : Fin 4) (hij : i ≠ j) : 1 < |n (select i) - n (select j)| := by
    rw [hsel]
    exact prescribedCoreSpectralGaps n (prescribedParametricNodeBoxes q hq) _ _
      (fun h ↦ hij (Fin.castAdd_injective 4 2 h))
  have hnode (i : Fin 8) : n i = centered i + 5 := by fin_cases i <;> rfl
  have hlevels (i : Fin 8) :
      (restartFourFminus q).eval (centered i) = 0 ∨ (restartFourFplus q).eval (centered i) = 0 := by
    fin_cases i <;>
      first | exact Or.inl (restartFourFminus_eval_minusRootBranch hq _) |
        exact Or.inr (restartFourFplus_eval_plusRootBranch hq _)
  have hbox (i : Fin 8) : centered i ∈ Set.Icc (-5 : ℝ) 5 := by
    have hn := (prescribedSpectralDerivativeBounds q hq i).1
    change n i ∈ Set.Ioo 1 10 at hn
    rw [hnode i] at hn
    exact ⟨by linarith only [hn.1], by linarith only [hn.2]⟩
  have hbase (i : Fin 8) := prescribedFixedPhaseFactors q hq (centered i) (hbox i) (hlevels i)
  have hbP (i : Fin 8) : supplementDyadic (-30) < |prescribedJointResidualFactor i (q, wP)| := by
    rw [hfacP i, mul_comm, ← div_eq_mul_inv]
    exact (hbase i).2.2.2.2.1
  have hbQ (i : Fin 8) : supplementDyadic (-30) < |prescribedJointResidualFactor i (q, wQ)| := by
    rw [hfacQ i, mul_comm, ← div_eq_mul_inv]
    exact (hbase i).2.2.2.2.2
  have hZP := fixedNormalization q wP hwP (hP 0) (hP 1) hbP
  have hZQ := fixedNormalization q wQ hwQ (hQ 0) (hQ 1) hbQ
  have hPbase : prescribedRawWeights d q a 0 0 = wP := by
    funext i
    fin_cases i <;> simp [prescribedRawWeights, wP, restartFourEmbeddedWeightP]
  have hsmall := (prescribedRawChartDisplacement d q a ζ E hδ).1
  rw [hPbase] at hsmall
  have hbound : (4 : ℝ) * supplementDyadic (-1000000) ≤ supplementDyadic (-900000) := by
    rw [show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic]]
    unfold supplementDyadic
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨hw, hdP, hZn, hpn, hclose⟩ := prescribedSignedRegularNearPhase q hq wP x.2
    hwP hmassP select hselectP hgap (hsmall.trans hbound) hbP hZP
  have hnear : ‖y.2 - wQ‖ < supplementDyadic (-900000) := by
    change ‖prescribedJointRawRestart x - wQ‖ < _
    have hmatch : prescribedJointRawRestart (q, wP) = wQ := hstepP
    rw [← hmatch]
    exact hclose hsmall
  obtain ⟨hw', hdQ, hZn', hpn', hback, _⟩ := prescribedSignedDistanceNearPhase q hq wQ y.2
    hwQ hmassQ select hselectQ hgap hnear.le hbQ hZQ
  have hDist : ‖(prescribedJointRawReturn x).2 - wP‖ ≤ 1 := by
    change ‖prescribedJointRawRestart (q, y.2) - wP‖ ≤ 1
    have hbaseReturn : prescribedJointRawRestart (q, wQ) = wP := hstepQ
    rw [← hbaseReturn]
    apply (hback.trans (mul_le_mul_of_nonneg_left hnear.le (zpow_pos (by norm_num) _).le)).trans
    unfold supplementDyadic
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hnormP : ‖wP‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hwP i), ← hmassP]
    exact Finset.single_le_sum (fun j _ ↦ hwP j) (Finset.mem_univ i)
  have hnorm : ‖(prescribedJointRawReturn x).2‖ ≤ 2 := by
    calc
      _ = ‖((prescribedJointRawReturn x).2 - wP) + wP‖ := by rw [sub_add_cancel]
      _ ≤ ‖(prescribedJointRawReturn x).2 - wP‖ + ‖wP‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hDist hnormP
      _ = _ := by norm_num
  have hdetPos : 0 < supplementDyadic (-209) := zpow_pos (by norm_num) _
  have hnormPos : 0 < supplementDyadic (-80) := zpow_pos (by norm_num) _
  refine ⟨fun i ↦ ⟨hpn i, hpn' i⟩, abs_pos.mp (hdetPos.trans hdP),
    abs_pos.mp (hdetPos.trans hdQ), hnormPos.trans hZn, hnormPos.trans hZn', hnorm, ?_⟩
  exact prescribedTwoRestartSharpJet q hq x.2 hw hw' hdP hdQ hZn hZn'

theorem prescribedRawChartSharpRegularity : PrescribedRawChartSharpRegularity := by
  intro α c v qStar omega d hd q hq a ζ E ha hsmall x y
  obtain ⟨hFactor,_,_,_,_,hNorm,hDiff,hJet⟩ :=
    prescribedRawChartPhaseData α c v qStar omega hd q hq a ζ E ha hsmall
  exact ⟨hFactor,hNorm,hDiff,hJet⟩

theorem prescribedRawChartRegularity : PrescribedRawChartRegularity := by
  intro α c v qStar omega d hd q hq a ζ E ha hδ x y
  obtain ⟨hr, _, hs, hb⟩ := prescribedRawChartSharpRegularity α c v qStar omega hd q hq a ζ E ha hδ
  refine ⟨hr, hs, fun k hk ↦ (hb k hk).trans_le ?_⟩
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

end ForsytheCG
