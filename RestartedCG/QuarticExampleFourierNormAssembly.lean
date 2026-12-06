module

public import RestartedCG.QuarticExampleFourierNormAssemblyStatement

@[expose] public section


namespace ForsytheCG

private theorem mode_nonresonant {k : ℤ} (h₁ : k ≠ 1) (h₂ : k ≠ -1) : fourierNonresonant k := by
  by_cases h : k = 0
  · exact Or.inl h
  · right
    by_cases hpos : 0 ≤ k
    · rw [abs_of_nonneg (by exact_mod_cast hpos)]
      exact_mod_cast (show 2 ≤ k by omega)
    · rw [abs_of_nonpos (by exact_mod_cast (show k ≤ 0 by omega))]
      exact_mod_cast (show 2 ≤ -k by omega)

theorem prescribedFourierNormAssembly : PrescribedFourierNormAssembly := by
  intro E _ h y μ ν P A D hP hA hD hy hnon hfirst hneg hnegY hμ hν
  let K := (1 + A) * P ^ 2 * (1 + D)
  let C := 100 * K
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hK₁ : P * (1 + P * D) ≤ K := by
    have hsmall : 1 + P * D ≤ P * (1 + D) := by linarith only [hP]
    calc
      P * (1 + P * D) ≤ P * (P * (1 + D)) := mul_le_mul_of_nonneg_left hsmall hP₀
      _ = P ^ 2 * (1 + D) := by ring
      _ = 1 * (P ^ 2 * (1 + D)) := (one_mul _).symm
      _ ≤ (1 + A) * (P ^ 2 * (1 + D)) :=
        mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 1 + A) (by positivity : 0 ≤ P ^ 2 * (1 + D))
      _ = K := by dsimp only [K]; ring
  have hPK : P ≤ K :=
    (le_mul_of_one_le_right hP₀ (by nlinarith only [mul_nonneg hP₀ hD])).trans hK₁
  have hCnon : 7 * P ≤ C := by dsimp only [C]; linarith only [hPK, hK]
  have hCr : 12 * K ≤ C := by dsimp only [C]; linarith only [hK]
  have hfirst' : ‖h 1‖ ≤ 6 * K * ‖y 1‖ := by
    have hsmall : 1 + P * D ≤ P * (1 + D) := by linarith only [hP]
    calc
      _ ≤ ((1 + A) * (6 * P) * (P * (1 + D))) * ‖y 1‖ :=
        hfirst.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity)) (norm_nonneg _))
      _ = _ := by dsimp only [K]; ring
  have hlocal (k : ℤ) : (1 + (k : ℝ) ^ 2) * ‖h k‖ ^ 2 ≤ C ^ 2 * ‖y k‖ ^ 2 := by
    have hresonant : 2 * ‖h 1‖ ^ 2 ≤ C ^ 2 * ‖y 1‖ ^ 2 := by
      have h2 : 2 * ‖h 1‖ ≤ C * ‖y 1‖ := by
        calc
          _ ≤ 2 * (6 * K * ‖y 1‖) := mul_le_mul_of_nonneg_left hfirst' (by norm_num)
          _ = 12 * K * ‖y 1‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hCr (norm_nonneg _)
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖h 1‖) h2 2
      rw [mul_pow] at hsq
      nlinarith only [hsq, sq_nonneg ‖h 1‖]
    by_cases hk : k = 1
    · subst k
      convert hresonant using 1 <;> norm_num
    by_cases hk' : k = -1
    · subst k
      rw [hneg, hnegY]
      convert hresonant using 1 <;> norm_num
    have hden : 0 < 1 + |(k : ℝ)| := by positivity
    have hh : (1 + |(k : ℝ)|) * ‖h k‖ ≤ C * ‖y k‖ := by
      have hhk := hnon k (mode_nonresonant hk hk')
      rw [div_mul_eq_mul_div] at hhk
      have hh := (le_div_iff₀ hden).mp hhk
      simpa only [mul_comm (1 + |(k : ℝ)|)] using
        hh.trans (mul_le_mul_of_nonneg_right hCnon (norm_nonneg _))
    have hW : 1 + (k : ℝ) ^ 2 ≤ (1 + |(k : ℝ)|) ^ 2 := by
      nlinarith only [sq_abs (k : ℝ), abs_nonneg (k : ℝ)]
    calc
      _ ≤ (1 + |(k : ℝ)|) ^ 2 * ‖h k‖ ^ 2 := mul_le_mul_of_nonneg_right hW (sq_nonneg _)
      _ = ((1 + |(k : ℝ)|) * ‖h k‖) ^ 2 := by rw [mul_pow]
      _ ≤ (C * ‖y k‖) ^ 2 := pow_le_pow_left₀ (by positivity) hh _
      _ = _ := by rw [mul_pow]
  have hsummable := Summable.of_nonneg_of_le (fun k ↦ by positivity) hlocal (hy.mul_left (C ^ 2))
  have hsum := hsummable.tsum_le_tsum hlocal (hy.mul_left (C ^ 2))
  rw [tsum_mul_left] at hsum
  let Y := Real.sqrt ((2 * Real.pi) * ∑' k, ‖y k‖ ^ 2)
  have hY₁ : ‖y 1‖ ≤ Y := by
    have hterm := hy.le_tsum 1 (fun _ _ ↦ sq_nonneg _)
    have hT : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    have hsumNonneg : 0 ≤ ∑' k, ‖y k‖ ^ 2 := tsum_nonneg (fun _ ↦ sq_nonneg _)
    have hle : ‖y 1‖ ^ 2 ≤ (2 * Real.pi) * ∑' k, ‖y k‖ ^ 2 :=
      hterm.trans (le_mul_of_one_le_left hsumNonneg hT)
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Y] using Real.sqrt_le_sqrt hle
  have hμK : |μ| ≤ C * Y := by
    have hdiv : P * ‖y 1‖ / A ≤ P * ‖y 1‖ := div_le_self (by positivity) hA
    exact hμ.trans (hdiv.trans ((mul_le_mul hPK hY₁ (norm_nonneg _) hK).trans (by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      dsimp only [C]
      linarith only [hK])))
  have hνK : |ν| ≤ C * Y := by
    have hdiv : P * ‖y 1‖ / A ≤ P * ‖y 1‖ := div_le_self (by positivity) hA
    calc
      _ ≤ (1 + P * D) * (P * ‖y 1‖ / A) := hν
      _ ≤ (1 + P * D) * (P * ‖y 1‖) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (P * (1 + P * D)) * ‖y 1‖ := by ring
      _ ≤ K * Y := mul_le_mul hK₁ hY₁ (norm_nonneg _) hK
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hK]) (Real.sqrt_nonneg _)
  have hCeq : 100 * (1 + A) * P ^ 2 * (1 + D) = C := by dsimp only [C, K]; ring
  rw [hCeq]
  refine ⟨hsummable, max_le ?_ (max_le hμK hνK)⟩
  have hH := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * Real.pi))
  simpa only [mul_left_comm (2 * Real.pi) (C ^ 2), Real.sqrt_mul (sq_nonneg C),
    Real.sqrt_sq_eq_abs, abs_of_nonneg hC, Y] using hH

end ForsytheCG

#print axioms ForsytheCG.prescribedFourierNormAssembly
