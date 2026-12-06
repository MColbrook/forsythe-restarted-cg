module

public import RestartedCG.QuarticExampleTangentReconstructionStatement

@[expose] public section


namespace ForsytheCG

theorem prescribedTangentReconstruction : PrescribedTangentReconstruction := by
  intro C₀ x Δ R V hCpos hC hX hGap hΔ hV₀ hR hRate j
  let U (h : Fin 2) := V 2 * x h + V 1
  have hU (h : Fin 2) : |U h| ≤ (2 : ℝ) ^ 39 := by
    have hEq : Δ h * U h = -(C₀ / 2) * R h - 2 * V 0 := by
      rw [hRate h]
      dsimp [U]
      field_simp [hCpos.ne']
      ring
    have hC' : |-(C₀ / 2)| ≤ (1 : ℝ) / 2 := by
      rw [abs_neg, abs_of_pos (by positivity)]
      linarith only [hC]
    have hBound : |Δ h| * |U h| ≤ (1 : ℝ) / 2 * (2 ^ 19) + 2 * (2 ^ 29) := by
      rw [← abs_mul, hEq]
      calc
        _ ≤ |-(C₀ / 2) * R h| + |2 * V 0| := abs_sub _ _
        _ ≤ _ := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact add_le_add (mul_le_mul hC' (hR h) (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hV₀ (by norm_num))
    have hLow := mul_le_mul_of_nonneg_right (hΔ h) (abs_nonneg (U h))
    linarith only [hLow, hBound]
  have hV₂ : |V 2| ≤ (2 : ℝ) ^ 40 := by
    have hEq : (x 1 - x 0) * V 2 = U 1 - U 0 := by
      dsimp [U]
      ring
    have hAbs := (abs_sub (U 1) (U 0)).trans (add_le_add (hU 1) (hU 0))
    rw [← hEq, abs_mul] at hAbs
    have hLow := mul_le_mul_of_nonneg_right hGap (abs_nonneg (V 2))
    linarith only [hLow, hAbs]
  have hV₁ : |V 1| ≤ (2 : ℝ) ^ 43 := by
    have hEq : V 1 = U 0 - V 2 * x 0 := by dsimp [U]; ring
    rw [hEq]
    calc
      _ ≤ |U 0| + |V 2 * x 0| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ 39 + (2 : ℝ) ^ 40 * 5 := by
        rw [abs_mul]
        exact add_le_add (hU 0) (mul_le_mul hV₂ (hX 0) (abs_nonneg _) (by positivity))
      _ ≤ _ := by norm_num
  fin_cases j
  · exact hV₀.trans (by norm_num)
  · exact hV₁
  · exact hV₂.trans (by norm_num)

end ForsytheCG

#print axioms ForsytheCG.prescribedTangentReconstruction
