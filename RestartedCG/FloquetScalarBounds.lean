module

public import RestartedCG.FloquetScalarBoundsStatement
public import RestartedCG.FloquetDisks

@[expose] public section


open Metric Set

namespace ForsytheCG

theorem normFloquetScalarPower (T t : ℝ) (z : ℂ) :
    ‖floquetScalarPower T t z‖ = Real.exp ((t/T)*Real.log ‖z‖) := by
  rw [floquetScalarPower, Complex.norm_exp]
  simp [Complex.mul_re, Complex.log_re]

private theorem expTwoLtNine : Real.exp 2 < 9 := by
  have h₁ := Real.exp_one_lt_d9.trans (show (2.7182818286 : ℝ) < 3 by norm_num)
  have hProd : Real.exp 1 * Real.exp 1 < (3 : ℝ)*3 :=
    mul_lt_mul h₁ h₁.le (Real.exp_pos _ ) (by norm_num)
  rw [← Real.exp_add] at hProd
  convert hProd using 1 <;> norm_num

set_option maxHeartbeats 850000 in
theorem floquetScalarBounds : FloquetScalarBounds := by
  intro T hT hT' c r i z hz
  have hT₀ : 0 < T := by linarith
  have hET : Real.exp T < 9 := (Real.exp_lt_exp.mpr hT').trans expTwoLtNine
  have hE₀ : (1/9 : ℝ) < Real.exp (-T) := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (by norm_num) (Real.exp_pos T)]
    simpa only [one_mul] using hET
  have hE₁ : (1 : ℝ) ≤ Real.exp T := Real.one_le_exp hT₀.le
  have hE₂ : (1 : ℝ) ≤ Real.exp (2*T) := Real.one_le_exp (by positivity)
  have hE₂' : Real.exp (2*T) < 81 := by
    have h := mul_lt_mul hET hET.le (Real.exp_pos T) (show (0 : ℝ) ≤ 9 by norm_num)
    rw [← Real.exp_add, ← two_mul] at h
    norm_num at h
    exact h
  have hEm : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT₀.le)
  have hiD : ‖z-c i‖ ≤ r i := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hRadius : r i ≤ 1/16 := by
    fin_cases i
    · exact (show (1/64 : ℝ) ≤ 1/16 by norm_num)
    all_goals exact le_rfl
  let a := floquetDiskCentre T i
  have ha : (1/9 : ℝ) < a := by
    fin_cases i
    · exact hE₀
    · exact (show (1/9 : ℝ) < 1 by norm_num)
    · exact (show (1/9 : ℝ) < 1 by norm_num).trans_le hE₁
    · exact (show (1/9 : ℝ) < 1 by norm_num).trans_le hE₂
  have ha' : a ≤ 81 := by
    fin_cases i
    · exact hEm.trans (by norm_num)
    · exact (show (1 : ℝ) ≤ 81 by norm_num)
    · exact hET.le.trans (by norm_num)
    · exact hE₂'.le
  have ha₀ : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1/9).trans ha.le
  have hLowerRe : a - r i ≤ z.re := by
    have he := (Complex.abs_re_le_norm (z-c i)).trans hiD
    have he' := (abs_le.mp he).1
    change -(r i) ≤ z.re - a at he'
    linarith
  have hLower : (1/16 : ℝ) < ‖z‖ := by
    have hLow : 1/16 < a-r i := by
      by_cases h : i = 0
      · subst i
        change (1/16 : ℝ) < Real.exp (-T)-1/64
        linarith only [hE₀]
      · have ha1 : 1 ≤ a := by
          fin_cases i
          · exact (h rfl).elim
          · exact le_rfl
          · exact hE₁
          · exact hE₂
        linarith only [ha1,hRadius]
    exact hLow.trans_le (hLowerRe.trans (Complex.re_le_norm z))
  have hUpper : ‖z‖ < 128 := by
    have he := norm_le_norm_sub_add z (c i)
    change ‖z‖ ≤ ‖z-c i‖+‖(a : ℂ)‖ at he
    rw [Complex.norm_of_nonneg ha₀] at he
    linarith only [he, hiD, ha',hRadius]
  have hzPos : 0 < ‖z‖ := (by norm_num : (0 : ℝ) < 1/16).trans hLower
  have hLog₂ : Real.log 2 < 1 := by
    have he := Real.exp_one_gt_d9
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    exact (show (2 : ℝ) < 2.7182818283 by norm_num).trans he
  have hL128 : Real.log 128 = 7*Real.log 2 := by
    rw [show (128 : ℝ) = 2^7 by norm_num, Real.log_pow]
    norm_num
  have hL16 : Real.log (1/16) = -4*Real.log 2 := by
    rw [show (1/16 : ℝ) = (2^4)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    ring
  have hLL := Real.log_lt_log (show (0 : ℝ) < 1/16 by norm_num) hLower
  have hLU := Real.log_lt_log hzPos hUpper
  have hLogAbs : |Real.log ‖z‖| ≤ 7 := by
    rw [hL16] at hLL
    rw [hL128] at hLU
    exact abs_le.mpr ⟨by linarith only [hLL,hLog₂], by linarith only [hLU,hLog₂]⟩
  have hArg : |z.arg| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩
  have hLogNorm : ‖Complex.log z‖ < 12 := by
    have hn := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
    rw [Complex.log_re, Complex.log_im] at hn
    linarith only [hn,hLogAbs,hArg,Real.pi_lt_four]
  refine ⟨hLower,hUpper,hLogNorm,?_,?_,?_⟩
  · intro t ht
    have hu : t/T ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hT₀.le,(div_le_one hT₀).2 ht.2⟩
    have hL₀ : 0 ≤ Real.log 128 := Real.log_nonneg (by norm_num)
    have hAbs : |Real.log ‖z‖| ≤ Real.log 128 := by
      rw [hL16] at hLL
      rw [hL128]
      exact abs_le.mpr ⟨by linarith only [hLL, Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)],
        by linarith only [hLU,hL128]⟩
    have hBound (u : ℝ) (h : |u| ≤ 1) : Real.exp (u * Real.log ‖z‖) ≤ 128 := by
      rw [← Real.exp_log (show (0 : ℝ) < 128 by norm_num)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul h hAbs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
    constructor
    · rw [normFloquetScalarPower]
      exact hBound (t/T) (by rw [abs_of_nonneg hu.1]; exact hu.2)
    · rw [normFloquetScalarPower]
      exact hBound _ (by rw [neg_div, abs_neg, abs_of_nonneg hu.1]; exact hu.2)
  · rintro rfl t ht
    have h := (prescribedFloquetDisks T hT hT').2.2.1 z hz
    have hLog := Real.log_lt_log hzPos h
    rw [Real.log_exp] at hLog
    rw [normFloquetScalarPower]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (t/T)*(-(7*T/8)) := mul_le_mul_of_nonneg_left hLog.le (div_nonneg ht hT₀.le)
      _ = _ := by field_simp [hT₀.ne'] <;> ring
  · intro hi t ht
    have h := (prescribedFloquetDisks T hT hT').2.2.2 i hi z hz
    have hLog := Real.log_lt_log (Real.exp_pos _) h
    rw [Real.log_exp] at hLog
    rw [normFloquetScalarPower]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ((-t)/T)*(-(T/8)) := mul_le_mul_of_nonpos_left hLog.le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hT₀.le)
      _ = _ := by field_simp [hT₀.ne'] <;> ring

end ForsytheCG
