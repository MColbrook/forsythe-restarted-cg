module

public import RestartedCG.QuarticExampleNearFixedSheetStatement
public import RestartedCG.QuarticExampleRawCoefficientFormula
public import RestartedCG.QuarticExampleRawCoefficient
public import RestartedCG.QuarticExampleRawDeterminant
public import RestartedCG.QuarticExampleRawUpdate
public import RestartedCG.QuarticExampleSpectralDerivatives

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 1000000 in
theorem prescribedSignedDistanceNearPhase : PrescribedSignedDistanceNearPhase := by
  intro q hq w₀ w hw₀ hm select hmargin hgap hd hbase hden
  let nodes := fun i ↦ prescribedParametricNode i q
  let Γ := prescribedRawGram nodes w
  let Γ₀ := prescribedRawGram nodes w₀
  let c := fun j ↦ prescribedJointCoefficient j (q, w)
  let c₀ := fun j ↦ prescribedJointCoefficient j (q, w₀)
  have hn (i : Fin 8) := (prescribedSpectralDerivativeBounds q hq i).1
  have hTiny : 0 ≤ supplementDyadic (-900000) := (zpow_pos (by norm_num) _).le
  have hw₀le (i : Fin 8) : w₀ i ≤ 1 := by
    rw [← hm]
    exact Finset.single_le_sum (fun j _ ↦ hw₀ j) (Finset.mem_univ i)
  have hnorm₀ : ‖w₀‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hw₀ i)]
    exact hw₀le i
  have hw : ‖w‖ ≤ 2 := by
    calc
      _ = ‖(w - w₀) + w₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (hd.trans (by
        change (2 : ℝ) ^ (-900000 : ℤ) ≤ 1
        rw [← zpow_zero (2 : ℝ)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))) hnorm₀
      _ = _ := by norm_num
  have H := prescribedSignedGramPerturbation nodes w₀ w hn hw₀ select hmargin hgap hd
  have H₀ := prescribedSignedGramPerturbation nodes w₀ w₀ hn hw₀ select hmargin hgap
    (by simpa only [sub_self, norm_zero] using hTiny)
  have hΓ := prescribedDeterminantLowerFromInverse Γ H.1 (fun y ↦ (H.2 y).exists)
  have hΓ₀ := prescribedDeterminantLowerFromInverse Γ₀ H₀.1 (fun y ↦ (H₀.2 y).exists)
  have hdenΓ : supplementDyadic (-209) < |(prescribedJointGram (q, w)).det| := by
    rw [prescribedJointGram_eq_raw]
    exact hΓ
  have hdenΓ₀ : supplementDyadic (-209) < |(prescribedJointGram (q, w₀)).det| := by
    rw [prescribedJointGram_eq_raw]
    exact hΓ₀
  have hr : 0 < supplementDyadic (-209) := zpow_pos (by norm_num) _
  have hc := prescribedJointCoefficientFormula q w (abs_pos.mp (hr.trans hdenΓ))
  have hc₀ := prescribedJointCoefficientFormula q w₀ (abs_pos.mp (hr.trans hdenΓ₀))
  obtain ⟨c₀', c', h₀', h', hnorm₀', hnorm', hdiff⟩ :=
    prescribedRawCoefficientStability nodes w₀ w hn hw₀ hm select hmargin hgap hd
  have ec : c' = c := (H.2 _).unique h' hc
  have ec₀ : c₀' = c₀ := (H₀.2 _).unique h₀' hc₀
  rw [ec, ec₀] at hdiff
  rw [ec] at hnorm'
  rw [ec₀] at hnorm₀'
  have Hres := prescribedRawFactorStability nodes w₀ w c₀ c hn
    (fun i ↦ by rw [abs_of_nonneg (hw₀ i)]; exact hw₀le i) hd hnorm₀' hnorm' hdiff hbase hden
  have Hupdate := prescribedRawUpdateStability nodes w₀ w c₀ c hn
    (fun i ↦ ⟨hw₀ i, hw₀le i⟩) hd hnorm₀' hnorm' hdiff hbase hden
  exact ⟨hw, hdenΓ, Hres.2.1, Hres.1, Hupdate.1, Hupdate.2⟩

theorem prescribedSignedRegularNearPhase : PrescribedSignedRegularNearPhase := by
  intro q hq w₀ w hw₀ hm select hmargin hgap hd hbase hden
  obtain ⟨hw, hΓ, hZ, hfactor, _, hnext⟩ :=
    prescribedSignedDistanceNearPhase q hq w₀ w hw₀ hm select hmargin hgap hd hbase hden
  exact ⟨hw, hΓ, hZ, hfactor, hnext⟩

end ForsytheCG