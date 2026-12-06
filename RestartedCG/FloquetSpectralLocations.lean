module

public import RestartedCG.FloquetSpectralLocationsStatement
public import RestartedCG.FloquetDisks

@[expose] public section


open Metric Set

namespace ForsytheCG

theorem prescribedFloquetSpectralLocations : PrescribedFloquetSpectralLocations := by
  intro T ω hT hT₂ hNear c r eig
  let δ := T*ω - 2*Real.pi
  have hPhase : Complex.exp (Complex.I * ((T*ω : ℝ) : ℂ)) = Complex.exp (Complex.I * (δ : ℂ)) := by
    have hArg : Complex.I * ((T*ω : ℝ) : ℂ) = ((2*Real.pi : ℝ) : ℂ) * Complex.I + Complex.I * (δ : ℂ) := by
      simp only [δ, Complex.ofReal_sub]
      ring
    rw [hArg, Complex.exp_add]
    have hPeriod := Complex.exp_mul_I_periodic 0
    simp only [zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hPeriod
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hPeriod, one_mul]
  have hPhaseNeg : Complex.exp (Complex.I * ((-(T*ω) : ℝ) : ℂ)) = Complex.exp (Complex.I * ((-δ : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_neg, mul_neg, Complex.exp_neg, hPhase]
  have hDev : ‖Complex.exp (Complex.I * ((T*ω : ℝ) : ℂ)) - 1‖ ≤ 1/2048 := by
    rw [hPhase]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by
      simpa only [Real.norm_eq_abs, δ] using hNear)
  have hDevNeg : ‖Complex.exp (Complex.I * ((-(T*ω) : ℝ) : ℂ)) - 1‖ ≤ 1/2048 := by
    rw [hPhaseNeg]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by
      simpa only [Real.norm_eq_abs, abs_neg, δ] using hNear)
  have hexpT : Real.exp T < 9 := by
    have he : Real.exp 2 = Real.exp 1 ^ 2 := by rw [pow_two, ← Real.exp_add]; norm_num
    calc
      _ < Real.exp 2 := Real.exp_lt_exp.mpr hT₂
      _ = _ := he
      _ < (3:ℝ)^2 := by
        have h := Real.exp_one_lt_d9.trans (show (2.7182818286 : ℝ) < 3 by norm_num)
        have h1 := mul_lt_mul_of_pos_right h (Real.exp_pos 1)
        have h2 := mul_lt_mul_of_pos_left h (show (0 : ℝ) < 3 by norm_num)
        nlinarith only [h1, h2]
      _ = _ := by norm_num
  have hDevT (v : ℂ) (hv : ‖v-1‖ ≤ 1/2048) : ‖(Real.exp T : ℂ)*v - Real.exp T‖ ≤ 1/128 := by
    rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos T).le]
    exact (mul_le_mul hexpT.le hv (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 9)).trans (by norm_num)
  have hArg (i : Fin 7) : (T : ℂ) * fourierSpectrumValue ω i =
      ((T * fourierSpectrumReal i : ℝ) : ℂ) + Complex.I * ((T * fourierSpectrumImaginary i * ω : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [fourierSpectrumValue, Complex.mul_re, Complex.mul_im] <;> ring
  have hEig (i : Fin 7) : eig i = (Real.exp (T * fourierSpectrumReal i) : ℂ) *
      Complex.exp (Complex.I * ((T * fourierSpectrumImaginary i * ω : ℝ) : ℂ)) := by
    change Complex.exp ((T : ℂ) * fourierSpectrumValue ω i) = _
    rw [hArg, Complex.exp_add, Complex.ofReal_exp]
  have hStable : eig 0 = c 0 := by
    rw [hEig]
    change (Real.exp (T * (-1)) : ℂ) * Complex.exp (Complex.I * ((T * 0 * ω : ℝ) : ℂ)) =
      (Real.exp (-T) : ℂ)
    simp
  have hUnstable : eig 1 = c 3 := by
    rw [hEig]
    change (Real.exp (T * 2) : ℂ) * Complex.exp (Complex.I * ((T * 0 * ω : ℝ) : ℂ)) =
      (Real.exp (2*T) : ℂ)
    simp [mul_comm]
  have hDevAll (j : Fin 7) : ‖eig j-c (floquetComparisonDisk j)‖ ≤ 1/128 := by
    fin_cases j
    · change ‖eig 0 - c 0‖ ≤ 1/128
      rw [hStable, sub_self, norm_zero]; norm_num
    · change ‖eig 1 - c 3‖ ≤ 1/128
      rw [hUnstable, sub_self, norm_zero]; norm_num
    · rw [hEig]
      change ‖(Real.exp (T*0) : ℂ) * Complex.exp (Complex.I * ((T*1*ω : ℝ) : ℂ)) - 1‖ ≤ 1/128
      simpa using hDev.trans (by norm_num : (1/2048 : ℝ) ≤ 1/128)
    · rw [hEig]
      change ‖(Real.exp (T*0) : ℂ) * Complex.exp (Complex.I * ((T*(-1)*ω : ℝ) : ℂ)) - 1‖ ≤ 1/128
      simpa [neg_mul] using hDevNeg.trans (by norm_num : (1/2048 : ℝ) ≤ 1/128)
    · rw [hEig]
      change ‖(Real.exp (T*1) : ℂ) * Complex.exp (Complex.I * ((T*0*ω : ℝ) : ℂ)) - Real.exp T‖ ≤ 1/128
      simp
    · rw [hEig]
      change ‖(Real.exp (T*1) : ℂ) * Complex.exp (Complex.I * ((T*1*ω : ℝ) : ℂ)) - Real.exp T‖ ≤ 1/128
      simpa using hDevT _ hDev
    · rw [hEig]
      change ‖(Real.exp (T*1) : ℂ) * Complex.exp (Complex.I * ((T*(-1)*ω : ℝ) : ℂ)) - Real.exp T‖ ≤ 1/128
      simpa [neg_mul] using hDevT _ hDevNeg
  have hRadius (i : Fin 4) : (1/128 : ℝ) < r i := by fin_cases i <;> norm_num [r, floquetDiskRadius]
  refine ⟨fun j ↦ ?_, fun z hz j ↦ ?_⟩
  · exact (mem_ball.mpr (by rw [dist_eq_norm]; exact (hDevAll j).trans_lt (hRadius _)))
  · by_cases hj : j = 0
    · subst j
      change 1/64 ≤ ‖z - eig 0‖
      rw [hStable, ← dist_eq_norm]
      exact le_of_not_gt (hz 0)
    · have hdisk : floquetComparisonDisk j ≠ 0 := by fin_cases j <;> first | contradiction | decide
      have hrad : r (floquetComparisonDisk j) = 1/16 := by
        fin_cases j <;> first | contradiction | rfl
      have hCenter : (1/16 : ℝ) ≤ ‖z-c (floquetComparisonDisk j)‖ := by
        rw [← hrad, ← dist_eq_norm]
        exact le_of_not_gt (hz _)
      have hTriangle := norm_sub_le_norm_sub_add_norm_sub z (eig j) (c (floquetComparisonDisk j))
      linarith only [hCenter, hTriangle, hDevAll j]

end ForsytheCG
