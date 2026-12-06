module

public import RestartedCG.PrescribedCenterTubeStatement
public import RestartedCG.QuarticExampleContractions

@[expose] public section


namespace ForsytheCG

private theorem tubeStartDyadic : (prescribedStart : ℝ) = supplementDyadic 1200000000 :=
  prescribedCGScales.2.2.2.2.2

attribute [local irreducible] prescribedStart

private theorem tubeDyadicMul (i j : ℤ) :
    supplementDyadic i*supplementDyadic j = supplementDyadic (i+j) :=
  (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) i j).symm

set_option maxHeartbeats 1600000 in
theorem prescribedCenterTube : PrescribedCenterTube := by
  intro a V E z₀ ha hCenter
  have hd (i : ℤ) : 0 < supplementDyadic i := zpow_pos (by norm_num) _
  have hPow (i j : ℤ) (h : i ≤ j) : supplementDyadic i ≤ supplementDyadic j :=
    zpow_le_zpow_right₀ (by norm_num) h
  have hOne : supplementDyadic 0 = 1 := by norm_num [supplementDyadic]
  have hSmall : supplementDyadic (-100) ≤ 1 := (hPow _ _ (by norm_num)).trans_eq hOne
  have hOneLarge : 1 ≤ supplementDyadic 500001 := hOne ▸ hPow _ _ (by norm_num)
  have hV (i : Fin 4) : |V i| ≤ supplementDyadic 500001 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm V i).trans (by linarith only [abs_nonneg (E 0),abs_nonneg (E 1),hCenter])
  have hE (g : Fin 2) : |E g| ≤ supplementDyadic 500001 := by
    fin_cases g
    · change |E 0| ≤ _
      linarith only [norm_nonneg V,abs_nonneg (E 1),hCenter]
    · change |E 1| ≤ _
      linarith only [norm_nonneg V,abs_nonneg (E 0),hCenter]
  have hz₀ : ‖z₀‖ ≤ supplementDyadic 500001 := by
    apply (pi_norm_le_iff_of_nonneg (hd _).le).mpr
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i <;>
      first | exact ha.trans hOneLarge | exact hV 0 | exact hV 1 | exact hV 2 | exact hV 3 |
        exact hE 0 | exact hE 1
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    have hc (i : Fin 7) : |u i-z₀ i| ≤ supplementDyadic (-100) := by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using (norm_le_pi_norm (u-z₀) i).trans hu
    refine ⟨(hc 0).trans (hPow _ _ (by norm_num)),?_,?_,?_⟩
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      rw [Real.norm_eq_abs]
      fin_cases i
      · exact (hc 1).trans hSmall
      · exact (hc 2).trans hSmall
      · exact (hc 3).trans hSmall
      · exact (hc 4).trans hSmall
    · intro g
      fin_cases g
      · exact (hc 5).trans (hPow _ _ (by norm_num))
      · exact (hc 6).trans (hPow _ _ (by norm_num))
    · calc
        ‖u‖ ≤ ‖u-z₀‖+‖z₀‖ := by simpa only [sub_add_cancel] using norm_add_le (u-z₀) z₀
        _ ≤ supplementDyadic 500001+supplementDyadic 500001 :=
          add_le_add (hu.trans (hSmall.trans hOneLarge)) hz₀
        _ = _ := by
          rw [← two_mul,show (2 : ℝ) = supplementDyadic 1 by norm_num [supplementDyadic],tubeDyadicMul]
          rfl
  · rw [tubeDyadicMul]
    exact hPow _ _ (by norm_num)
  · rw [tubeDyadicMul]
    calc
      _ ≤ supplementDyadic (-101)+supplementDyadic (-101) :=
        add_le_add (hPow _ _ (by norm_num)) (hPow _ _ (by norm_num))
      _ = _ := by
        rw [← two_mul,show (2 : ℝ) = supplementDyadic 1 by norm_num [supplementDyadic],tubeDyadicMul]
        rfl
  · have hGeneral (N : ℕ) (hN : (N : ℝ) = supplementDyadic 1200000000) (k : ℕ) :
        0 < ((N+k : ℕ) : ℝ)⁻¹ ∧ ((N+k : ℕ) : ℝ)⁻¹ ≤ supplementDyadic (-2000000) ∧
        (Real.sqrt ((N+k : ℕ) : ℝ))⁻¹ ≤ supplementDyadic (-81000000) := by
      have hn : (N : ℝ) ≤ ((N+k : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
      rw [hN] at hn
      have ht : 0 < ((N+k : ℕ) : ℝ) := (hd _).trans_le hn
      refine ⟨inv_pos.2 ht,?_,?_⟩
      · rw [show supplementDyadic (-2000000) = (supplementDyadic 2000000)⁻¹ from zpow_neg _ _]
        exact (inv_le_inv₀ ht (hd _)).2 ((hPow _ _ (by norm_num)).trans hn)
      · have hS : supplementDyadic 81000000 ≤ Real.sqrt ((N+k : ℕ) : ℝ) := by
          rw [Real.le_sqrt (hd _).le ht.le, pow_two,tubeDyadicMul]
          exact (hPow _ _ (by norm_num)).trans hn
        rw [show supplementDyadic (-81000000) = (supplementDyadic 81000000)⁻¹ from zpow_neg _ _]
        exact (inv_le_inv₀ (Real.sqrt_pos.2 ht) (hd _)).2 hS
    exact hGeneral prescribedStart tubeStartDyadic

end ForsytheCG
