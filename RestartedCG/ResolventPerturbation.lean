module

public import RestartedCG.ResolventPerturbationStatement

@[expose] public section


namespace ForsytheCG

theorem resolventPerturbation : ResolventPerturbation := by
  intro A _ _ _ L₀ R₀ E C hC hL₀ hR₀ hC₀ hPert
  let T := R₀ * E
  have hT : ‖T‖ ≤ 1/2 := (norm_mul_le R₀ E).trans
    ((mul_le_mul_of_nonneg_right hC₀ (norm_nonneg E)).trans hPert)
  have hsmall : ‖-T‖ < 1 := by rw [norm_neg]; exact hT.trans_lt (by norm_num)
  let u := Units.oneSub (-T) hsmall
  have hu : (u : A) = 1 + T := by
    change (Units.oneSub (-T) hsmall : A) = _
    rw [Units.val_oneSub, sub_neg_eq_add]
  have hU : ‖(↑u⁻¹ : A)‖ ≤ 2 := by
    have he : (↑u⁻¹ : A) = 1 - (↑u⁻¹ : A) * T := by
      have h := Units.inv_mul u
      rw [hu, mul_add, mul_one] at h
      rw [← h, add_sub_cancel_right]
    have he' : ‖(↑u⁻¹ : A)‖ ≤ 1 + ‖(↑u⁻¹ : A)‖ * (1/2) := by
      nth_rw 1 [he]
      calc
        _ ≤ ‖(1 : A)‖ + ‖(↑u⁻¹ : A) * T‖ := norm_sub_le _ _
        _ ≤ 1 + ‖(↑u⁻¹ : A)‖ * (1/2) := by
          rw [norm_one]
          exact add_le_add le_rfl ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hT (norm_nonneg _)))
    linarith only [he']
  let R := (↑u⁻¹ : A) * R₀
  have hLfact : L₀ + E = L₀ * u := by
    rw [hu, mul_add, mul_one, show L₀ * T = E by change L₀ * (R₀ * E) = E; rw [← mul_assoc, hL₀, one_mul]]
  have hL : (L₀ + E) * R = 1 := by
    rw [hLfact]
    change (L₀ * (u : A)) * ((↑u⁻¹ : A) * R₀) = 1
    rw [mul_assoc, ← mul_assoc (u : A), Units.mul_inv, one_mul, hL₀]
  have hR : R * (L₀ + E) = 1 := by
    rw [hLfact]
    change (↑u⁻¹ : A) * R₀ * (L₀ * (u : A)) = 1
    rw [mul_assoc, ← mul_assoc R₀, hR₀, one_mul, Units.inv_mul]
  have hNorm : ‖R‖ ≤ 2 * C :=
    (norm_mul_le _ _).trans (mul_le_mul hU hC₀ (norm_nonneg _) (by norm_num))
  have hDiff : R-R₀ = -(R*E*R₀) := by
    have he : R + R*E*R₀ = R₀ := by
      calc
        _ = (R*(L₀+E))*R₀ := by rw [mul_add, add_mul, mul_assoc R L₀ R₀, hL₀, mul_one]
        _ = _ := by rw [hR, one_mul]
    calc
      _ = R - (R+R*E*R₀) := congrArg (fun t ↦ R-t) he.symm
      _ = _ := by abel
  refine ⟨R, hL, hR, hNorm, ?_⟩
  rw [hDiff, norm_neg]
  calc
    _ ≤ ‖R‖ * ‖E‖ * ‖R₀‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (2*C) * ‖E‖ * C := mul_le_mul (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
      hC₀ (norm_nonneg _) (by positivity)
    _ = _ := by ring

end ForsytheCG
