module

public import RestartedCG.ProjectorExponentialStatement
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic

@[expose] public section


open Set NormedSpace

namespace ForsytheCG

theorem projectorExponential : ProjectorExponential := by
  classical
  intro A _ _ _ ι _ J P eig hSum hJP t
  have hpow (i : ι) (n : ℕ) : (t • J) ^ n * P i = (t * eig i) ^ n • P i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, smul_mul_assoc, hJP, smul_smul, smul_smul,
        pow_succ']
      congr 1
      ring
  have hE (i : ι) : exp (t • J) * P i = Complex.exp (t * eig i) • P i := by
    have hL := (exp_series_hasSum_exp' (𝕂 := ℂ) (t • J)).mul_right (P i)
    have hR := ((exp_series_hasSum_exp' (𝕂 := ℂ) (t * eig i))).smul_const (P i)
    have hE : (fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹) • (t • J) ^ n) * P i) =
        fun n : ℕ ↦ (((n.factorial : ℂ)⁻¹) • (t * eig i) ^ n) • P i := by
      funext n
      rw [smul_mul_assoc, hpow, smul_smul, smul_eq_mul]
    rw [hE] at hL
    simpa only [Complex.exp_eq_exp_ℂ] using hL.unique hR
  calc
    exp (t • J) = exp (t • J) * (∑ i, P i) := by rw [hSum, mul_one]
    _ = ∑ i, exp (t • J) * P i := Finset.mul_sum _ _ _
    _ = _ := Finset.sum_congr rfl fun i _ ↦ hE i

private theorem comparisonDyadic (u v : ℤ) :
    supplementDyadic u * supplementDyadic v = supplementDyadic (u + v) := by
  exact (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) u v).symm

theorem prescribedComparisonGrowth : PrescribedComparisonGrowth := by
  classical
  intro A _ _ _ J P ω hSum hJP hProd hP
  let P₀ := supplementDyadic 18100000
  have hP₀ : 0 ≤ P₀ := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hRe (t : ℝ) (i : Fin 7) :
      ‖Complex.exp ((t : ℂ) * fourierSpectrumValue ω i)‖ =
        Real.exp (t * fourierSpectrumReal i) := by
    rw [Complex.norm_exp, Complex.mul_re]
    simp [fourierSpectrumValue]
  have hDec (t : ℝ) := projectorExponential A (Fin 7) J P (fourierSpectrumValue ω) hSum hJP (t : ℂ)
  have hAct (t : ℝ) (i : Fin 7) :
      exp ((t : ℂ) • J) * P i = Complex.exp ((t : ℂ) * fourierSpectrumValue ω i) • P i := by
    rw [hDec, Finset.sum_mul]
    simp only [smul_mul_assoc, hProd]
    rw [Finset.sum_eq_single i]
    · simp
    · exact fun j _ hji ↦ by simp only [if_neg hji, smul_zero]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  have h8 : (8 : ℝ) * P₀ = supplementDyadic 18100003 := by
    rw [show (8 : ℝ) = supplementDyadic 3 by norm_num [supplementDyadic]]
    exact comparisonDyadic _ _
  have h512 : (512 : ℝ) * P₀ = supplementDyadic 18100009 := by
    rw [show (512 : ℝ) = supplementDyadic 9 by norm_num [supplementDyadic]]
    exact comparisonDyadic _ _
  have hexp4 : Real.exp 4 ≤ 64 := by
    have hpow := pow_le_pow_left₀ (Real.exp_pos 1).le
      (show Real.exp 1 ≤  11 / 4 from Real.exp_one_lt_d9.le.trans (by norm_num)) 4
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith only [hpow]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [hDec]
    have hfac (i : Fin 7) : Real.exp (t * fourierSpectrumReal i) ≤ 64 := by
      apply (Real.exp_le_exp.2 _).trans hexp4
      have hi : fourierSpectrumReal i ≤ 2 := by fin_cases i <;> norm_num [fourierSpectrumReal]
      exact (mul_le_mul_of_nonneg_left hi ht.1).trans (by nlinarith [ht.2])
    calc
      _ ≤ ∑ i : Fin 7, ‖Complex.exp ((t : ℂ) * fourierSpectrumValue ω i) • P i‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : Fin 7, 64 * P₀ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, hRe]
        exact mul_le_mul (hfac i) (hP i) (norm_nonneg _) (by norm_num)
      _ ≤ 512 * P₀ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin];
                         norm_num; linarith only [hP₀]
      _ = _ := h512
  · intro t _
    rw [hAct t 0, norm_smul, hRe]
    have h0 : fourierSpectrumReal 0 = -1 := rfl
    rw [h0, mul_neg_one, ← h8]
    have h := mul_le_mul_of_nonneg_left (hP 0) (Real.exp_pos (-t)).le
    nlinarith only [h, mul_nonneg hP₀ (Real.exp_pos (-t)).le]
  · intro t ht
    have hsum' : (∑ i ∈ (Finset.univ.erase (0 : Fin 7)), P i) = 1 - P 0 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hSum]
    rw [← hsum', Finset.mul_sum]
    simp only [hAct]
    have hfac (i : Fin 7) (hi : i ≠ 0) : Real.exp (t * fourierSpectrumReal i) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hRe0 : 0 ≤ fourierSpectrumReal i := by
        fin_cases i <;> first | contradiction | norm_num [fourierSpectrumReal]
      exact mul_nonpos_of_nonpos_of_nonneg ht hRe0
    calc
      _ ≤ ∑ i ∈ Finset.univ.erase (0 : Fin 7), ‖Complex.exp ((t : ℂ) * fourierSpectrumValue ω i) • P i‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.univ.erase (0 : Fin 7), P₀ := Finset.sum_le_sum fun i hi ↦ by
        rw [norm_smul, ← one_mul P₀, hRe]
        exact mul_le_mul (hfac i (Finset.mem_erase.mp hi).1) (hP i) (norm_nonneg _) zero_le_one
      _ ≤ 8 * P₀ := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
        norm_num
        linarith only [hP₀]
      _ = _ := h8

end ForsytheCG
