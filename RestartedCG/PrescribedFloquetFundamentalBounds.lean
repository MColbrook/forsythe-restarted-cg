module

public import RestartedCG.PrescribedFloquetFundamentalBoundsStatement
public import RestartedCG.QuarticExampleMonodromy
public import RestartedCG.ProjectorExponential

@[expose] public section


open Set NormedSpace

namespace ForsytheCG

private theorem periodDyadicMul (m n : ℤ) :
    supplementDyadic m * supplementDyadic n = supplementDyadic (m + n) :=
  (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) _ _).symm

private theorem periodDyadicLE {m n : ℤ} (h : m ≤ n) :
    supplementDyadic m ≤ supplementDyadic n := zpow_le_zpow_right₀ (by norm_num) h

private theorem periodDyadicLT {m n : ℤ} (h : m < n) :
    supplementDyadic m < supplementDyadic n := zpow_lt_zpow_right₀ (by norm_num) h

private theorem periodDyadicNN (m : ℤ) : 0 ≤ supplementDyadic m := zpow_nonneg (by norm_num) _

set_option maxHeartbeats 2500000 in
theorem prescribedFloquetFundamentalBounds : PrescribedFloquetFundamentalBounds := by
  classical
  intro R _ _ _ J P ω T E X Y hT hT' hSum hJP hProd hP hE hX₀ hX' hPert hXY t ht
  let _ : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  let U := exp ((t : ℂ) • J)
  let V := exp ((-(t : ℂ)) • J)
  let P₀ := supplementDyadic 18100000
  let ε := supplementDyadic (-263799978)
  have hU : ‖U‖ ≤ supplementDyadic 18100009 :=
    (prescribedComparisonGrowth R J P ω hSum hJP hProd hP).1 t ⟨ht.1, ht.2.trans hT'.le⟩
  have hV : ‖V‖ ≤ supplementDyadic 18100006 := by
    rw [show V = ∑ i, Complex.exp ((-(t : ℂ)) * fourierSpectrumValue ω i) • P i from
      projectorExponential R (Fin 7) J P (fourierSpectrumValue ω) hSum hJP (-(t : ℂ))]
    have hExp2 : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have hb : Real.exp (1 : ℝ) ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      simpa only [show (3 : ℝ) * 3 = 9 by norm_num] using
        mul_le_mul hb hb (Real.exp_pos _).le (by norm_num)
    have hFac (i : Fin 7) : ‖Complex.exp ((-(t : ℂ)) * fourierSpectrumValue ω i)‖ ≤ 9 := by
      rw [Complex.norm_exp, Complex.mul_re]
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
        neg_zero, zero_mul, sub_zero, fourierSpectrumValue]
      apply (Real.exp_le_exp.mpr _).trans hExp2
      have hRe : -1 ≤ fourierSpectrumReal i := by fin_cases i <;> norm_num [fourierSpectrumReal]
      exact (mul_le_mul_of_nonpos_left hRe (neg_nonpos.mpr ht.1)).trans (by linarith only [ht.2, hT'])
    calc
      _ ≤ ∑ i : Fin 7, ‖Complex.exp ((-(t : ℂ)) * fourierSpectrumValue ω i) • P i‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : Fin 7, 9 * P₀ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul]
        exact mul_le_mul (hFac i) (hP i) (norm_nonneg _) (by norm_num)
      _ ≤ 64 * P₀ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num
        linarith only [periodDyadicNN 18100000]
      _ = _ := by rw [show (64 : ℝ) = supplementDyadic 6 by norm_num [supplementDyadic], periodDyadicMul]; norm_num
  have hInterval : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
  have hClose : ‖X t - U‖ < ε :=
    (prescribedMonodromyComparison R J P ω t E X ht.1 (ht.2.trans_lt hT') hSum hJP hProd hP
      (hE.mono hInterval) hX₀ (fun s hs ↦ hX' s (hInterval hs))
      (fun s hs ↦ hPert s (hInterval hs))).2
  have hInv : V * U = 1 := by
    dsimp only [V, U]
    rw [← exp_add_of_commute (((Commute.refl J).smul_left (-(t : ℂ))).smul_right (t : ℂ)),
      ← add_smul, neg_add_cancel, zero_smul, exp_zero]
  have hIdentity : Y t = V + V * (U - X t) * Y t := by
    rw [mul_sub, hInv, sub_mul, one_mul, mul_assoc, hXY t ht, mul_one]
    abel
  have hEps : 0 ≤ ε := periodDyadicNN _
  have hY : ‖Y t‖ ≤ ‖V‖ + (‖V‖ * ε) * ‖Y t‖ := by
    nth_rw 1 [hIdentity]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans ?_))
    apply mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hClose.le (norm_nonneg _)
  have hHalf : ‖V‖ * ε ≤ 1/2 := by
    calc
      _ ≤ supplementDyadic 18100006 * ε := mul_le_mul_of_nonneg_right hV hEps
      _ = supplementDyadic (-245699972) := by dsimp only [ε]; rw [periodDyadicMul]; norm_num
      _ ≤ supplementDyadic (-1) := periodDyadicLE (by norm_num)
      _ = _ := by norm_num [supplementDyadic]
  have hYcap : ‖Y t‖ ≤ supplementDyadic 18100007 := by
    have hn := mul_le_mul_of_nonneg_right hHalf (norm_nonneg (Y t))
    have h₂ : ‖Y t‖ ≤ 2 * ‖V‖ := by linarith only [hY, hn]
    exact (h₂.trans (mul_le_mul_of_nonneg_left hV (by norm_num))).trans_eq (by
      rw [show (2 : ℝ) = supplementDyadic 1 from (zpow_one _).symm, periodDyadicMul]; norm_num)
  have hXcap : ‖X t‖ ≤ supplementDyadic 18100009 + ε := by
    have h := norm_le_norm_sub_add (X t) U
    exact h.trans (add_le_add hClose.le hU) |>.trans_eq (add_comm _ _)
  have hSmall : ε + supplementDyadic 18100007 < supplementDyadic 18100009 := by
    calc
      _ ≤ supplementDyadic 18100007 + supplementDyadic 18100007 :=
        add_le_add (periodDyadicLE (m := -263799978) (n := 18100007) (by norm_num)) le_rfl
      _ = supplementDyadic 18100008 := by
        rw [← two_mul, show (2 : ℝ) = supplementDyadic 1 from (zpow_one _).symm, periodDyadicMul]
        norm_num
      _ < supplementDyadic 18100009 := periodDyadicLT (by norm_num)
  calc
    _ ≤ (supplementDyadic 18100009 + ε) + supplementDyadic 18100007 := add_le_add hXcap hYcap
    _ < supplementDyadic 18100009 + supplementDyadic 18100009 := by linarith only [hSmall]
    _ = _ := by
      rw [← two_mul, show (2 : ℝ) = supplementDyadic 1 from (zpow_one _).symm, periodDyadicMul]
      norm_num

end ForsytheCG
