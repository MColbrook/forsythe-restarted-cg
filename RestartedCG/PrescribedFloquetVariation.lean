module

public import RestartedCG.PrescribedFloquetVariationStatement

@[expose] public section


open Set

namespace ForsytheCG

private theorem dyadicPos (j : ℤ) : 0 < supplementDyadic j := zpow_pos (by norm_num) _
private theorem dyadicMul (i j : ℤ) :
    supplementDyadic i * supplementDyadic j = supplementDyadic (i+j) :=
  (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) _ _).symm
private theorem dyadicLe {i j : ℤ} (h : i ≤ j) : supplementDyadic i ≤ supplementDyadic j :=
  zpow_le_zpow_right₀ (by norm_num) h
private theorem dyadicLt {i j : ℤ} (h : i < j) : supplementDyadic i < supplementDyadic j :=
  zpow_lt_zpow_right₀ (by norm_num) h

theorem prescribedFloquetFrequency : PrescribedFloquetFrequency := by
  intro ω ν Ω T hΩ hΩ₀ hT hT' hν
  have ht₀ : 0 < T := hT ▸ div_pos Real.two_pi_pos hΩ₀
  have he : T*(ω+ν) = 2*Real.pi := by
    rw [← hΩ,hT]
    exact div_mul_cancel₀ _ hΩ₀.ne'
  have hd : T*ω-2*Real.pi = -(T*ν) := by linarith only [he]
  rw [hd,abs_neg,abs_mul,abs_of_nonneg ht₀.le]
  calc
    _ ≤ 2*supplementDyadic (-359999999) := mul_le_mul hT'.le hν (abs_nonneg _) (by norm_num)
    _ = supplementDyadic (-359999998) := by
      rw [show (2 : ℝ) = supplementDyadic 1 from (zpow_one _).symm,dyadicMul]
      congr 1 <;> norm_num
    _ ≤ _ := by
      rw [show (1/2048 : ℝ) = supplementDyadic (-11) by norm_num [supplementDyadic]]
      exact dyadicLe (by norm_num)

set_option maxHeartbeats 750000 in
theorem prescribedFloquetVariation : PrescribedFloquetVariation := by
  intro E _ _ G₁ z γ J₁ q μ J qₚ radius amax D hμ hJ hγ hG t
  have hr : 0 ≤ radius := (dyadicPos _).le
  have hq : q ∈ Icc (q-radius) (q+radius) := ⟨sub_le_self _ hr,le_add_of_nonneg_right hr⟩
  have hqp : qₚ ∈ Icc (q-radius) (q+radius) := by
    obtain ⟨ha,hb⟩ := abs_le.mp hμ
    change q-radius ≤ q+μ ∧ q+μ ≤ q+radius
    exact ⟨by linarith only [ha], by linarith only [hb]⟩
  have hDist : ‖J qₚ-J q‖ ≤ supplementDyadic 24200001 * radius := by
    have he := (convex_Icc (q-radius) (q+radius)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hJ r hr).1.hasDerivWithinAt) (fun r hr ↦ (hJ r hr).2) hq hqp
    have ha : |qₚ-q| ≤ radius := by dsimp only [qₚ]; simpa only [add_sub_cancel_left] using hμ
    exact he.trans (mul_le_mul_of_nonneg_left ha (dyadicPos _).le)
  have hState : ‖G₁ qₚ (γ t)-J qₚ‖ ≤ D*amax := by
    have he := hG (γ t-z qₚ) (hγ t)
    rw [show z qₚ+(γ t-z qₚ) = γ t by abel] at he
    exact he.trans (mul_le_mul_of_nonneg_left (hγ t) (dyadicPos _).le)
  have hLess :
      D*amax + supplementDyadic 24200001*radius < supplementDyadic (-300000000) := by
    dsimp only [D,amax,radius]
    rw [dyadicMul,dyadicMul]
    have hA : supplementDyadic (3000000 + -499969998) ≤ supplementDyadic (-335799998) :=
      dyadicLe (by norm_num)
    have hB : supplementDyadic (24200001 + -359999999) ≤ supplementDyadic (-335799998) :=
      dyadicLe (by norm_num)
    calc
      _ ≤ 2*supplementDyadic (-335799998) := by linarith only [hA,hB]
      _ = supplementDyadic (-335799997) := by
        rw [show (2 : ℝ) = supplementDyadic 1 from (zpow_one _).symm,dyadicMul]
        congr 1 <;> norm_num
      _ < _ := dyadicLt (by norm_num)
  calc
    _ ≤ ‖G₁ qₚ (γ t)-J qₚ‖ + ‖J qₚ-J q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add hState hDist
    _ < _ := hLess

end ForsytheCG
