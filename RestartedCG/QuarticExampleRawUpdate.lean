module

public import RestartedCG.QuarticExampleRawUpdateStatement
public import RestartedCG.QuarticExampleRawResidual

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

theorem prescribedRawUpdateStability : PrescribedRawUpdateStability := by
  intro nodes w₀ w c₀ c hn hw hdist hc₀ hc hcd hp₀ hnormal₀
  let N := prescribedRawNumerator nodes w c
  let N₀ := prescribedRawNumerator nodes w₀ c₀
  let Z := prescribedRawNormalization nodes w c
  let Z₀ := prescribedRawNormalization nodes w₀ c₀
  let Δ := ‖w - w₀‖
  have hδ : 0 < supplementDyadic (-80) := by unfold supplementDyadic; positivity
  have hwa (i : Fin 8) : |w₀ i| ≤ 1 := by rw [abs_of_nonneg (hw i).1]; exact (hw i).2
  obtain ⟨_, hZ, hZd⟩ := prescribedRawFactorStability nodes w₀ w c₀ c hn hwa hdist
    hc₀ hc hcd hp₀ hnormal₀
  obtain ⟨_, hN⟩ := prescribedRawNumeratorPerturbation nodes w₀ w c₀ c hn hwa hc₀ hc hcd
  have hZpos : 0 < Z := hδ.trans hZ
  have hZ₀pos : 0 < Z₀ := (show 0 < supplementDyadic (-79) by unfold supplementDyadic; positivity).trans hnormal₀
  have hN₀ (i : Fin 8) : 0 ≤ N₀ i := mul_nonneg (hw i).1 (sq_nonneg _)
  have hfrac (i : Fin 8) : |N₀ i / Z₀| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (hN₀ i) hZ₀pos.le), div_le_iff₀ hZ₀pos, one_mul]
    exact Finset.single_le_sum (fun j _ ↦ hN₀ j) (Finset.mem_univ i)
  have hB : ‖prescribedRawUpdate nodes w c - prescribedRawUpdate nodes w₀ c₀‖ ≤
      supplementDyadic 325 * Δ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zpow_pos (by norm_num) _).le (norm_nonneg _))).mpr
    intro i
    change |N i / Z - N₀ i / Z₀| ≤ _
    rw [show N i / Z - N₀ i / Z₀ = ((N i - N₀ i) + (N₀ i / Z₀) * (Z₀ - Z)) / Z by
      field_simp [hZpos.ne', hZ₀pos.ne'] <;> ring]
    rw [abs_div, abs_of_nonneg hZpos.le, div_le_iff₀ hZpos]
    have he : |Z₀ - Z| ≤ supplementDyadic 244 * Δ := by rw [abs_sub_comm]; exact hZd
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    apply (add_le_add (hN i)
      (mul_le_mul (hfrac i) he (abs_nonneg _) zero_le_one)).trans
    rw [one_mul, ← add_mul]
    have hsum : supplementDyadic 241 + supplementDyadic 244 ≤ supplementDyadic 245 := by
      norm_num [supplementDyadic]
    apply (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)).trans
    have hh : supplementDyadic 245 = supplementDyadic 325 * supplementDyadic (-80) := by
      unfold supplementDyadic
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rfl
    rw [hh, mul_right_comm]
    exact mul_le_mul_of_nonneg_left hZ.le (mul_nonneg (zpow_pos (by norm_num) _).le (norm_nonneg _))
  refine ⟨hB, ?_⟩
  intro hsmall
  apply (hB.trans (mul_le_mul_of_nonneg_left hsmall (zpow_pos (by norm_num) _).le)).trans_lt
  have hfour : (4 : ℝ) = supplementDyadic 2 := by norm_num [supplementDyadic]
  rw [hfour]
  unfold supplementDyadic
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

end ForsytheCG