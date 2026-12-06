module

public import RestartedCG.QuarticExampleProjectorStatement
public import RestartedCG.QuarticExampleFourier

@[expose] public section


namespace ForsytheCG

private theorem norm_prod_continuousOperators {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (l : List (E →L[ℂ] E)) (C : ℝ)
    (hC : 0 ≤ C) (h : ∀ A ∈ l, ‖A‖ ≤ C) : ‖l.prod‖ ≤ C ^ l.length := by
  induction l with
  | nil =>
    change ‖ContinuousLinearMap.id ℂ E‖ ≤ C ^ 0
    simpa only [pow_zero] using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E))
  | cons A l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact (norm_mul_le A l.prod).trans (mul_le_mul (h A (by simp))
      (ih (fun B hB ↦ h B (by simp [hB]))) (norm_nonneg _) hC)

theorem prescribedFourierProjectorNorm : PrescribedFourierProjectorNorm := by
  intro d hd E _ _ J hJ j
  let ω := d.omegaStar
  let D := supplementDyadic 3000010
  have hω := prescribedFourierSpectrumBounds d hd
  let factor (i : Fin 6) : E →L[ℂ] E :=
    (fourierSpectrumValue ω j - fourierSpectrumValue ω (j.succAbove i))⁻¹ •
      (J - fourierSpectrumValue ω (j.succAbove i) • ContinuousLinearMap.id ℂ E)
  have hD5 : 5 < D := by
    have h₅ : (5 : ℝ) < supplementDyadic 3 := by norm_num [supplementDyadic]
    exact h₅.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
  have hfactor (i : Fin 6) : ‖factor i‖ ≤ D + 5 := by
    let k := j.succAbove i
    let z := fourierSpectrumValue ω j - fourierSpectrumValue ω k
    have hdiff : 1 ≤ ‖z‖ := hω.2.1 j k (Fin.succAbove_ne j i).symm
    have hinv : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv, ← inv_one]
      exact (inv_le_inv₀ (zero_lt_one.trans_le hdiff) zero_lt_one).mpr hdiff
    have hlinear : ‖J - fourierSpectrumValue ω k • ContinuousLinearMap.id ℂ E‖ ≤ D + 5 := by
      calc
        _ ≤ ‖J‖ + ‖fourierSpectrumValue ω k • ContinuousLinearMap.id ℂ E‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_smul]
          apply add_le_add hJ
          have h := mul_le_mul (hω.1 k).le
            (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E)) (norm_nonneg _) (by norm_num)
          simpa only [mul_one] using h
    change ‖z⁻¹ • (J - fourierSpectrumValue ω k • ContinuousLinearMap.id ℂ E)‖ ≤ _
    rw [norm_smul]
    simpa only [one_mul] using mul_le_mul hinv hlinear (norm_nonneg _) zero_le_one
  have hprod : ‖prescribedPolynomialProjector ω J j‖ ≤ (D + 5) ^ 6 := by
    have h := norm_prod_continuousOperators (List.ofFn factor) (D + 5)
      (by linarith only [hD5]) (fun A hA ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
        exact hfactor i)
    simpa only [prescribedPolynomialProjector, factor, List.length_ofFn] using h
  have htwo : 2 * D = supplementDyadic (1 + 3000010) := by
    dsimp only [D, supplementDyadic]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  calc
    _ ≤ (D + 5) ^ 6 := hprod
    _ ≤ (2 * D) ^ 6 := pow_le_pow_left₀ (by linarith only [hD5]) (by linarith only [hD5]) _
    _ = supplementDyadic 18000066 := by
      rw [htwo]
      change ((2 : ℝ) ^ (3000011 : ℤ)) ^ (6 : ℕ) = (2 : ℝ) ^ (18000066 : ℤ)
      rw [← zpow_natCast, ← zpow_mul]
      norm_num
    _ < _ := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

end ForsytheCG