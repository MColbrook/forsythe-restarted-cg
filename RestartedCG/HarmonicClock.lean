module

public import RestartedCG.HarmonicClockStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

private theorem logarithmic_step_bounds (k : ℝ) (hk : 0 < k) :
    (k + 1)⁻¹ ≤ Real.log (k + 1) - Real.log k ∧
      Real.log (k + 1) - Real.log k ≤ k⁻¹ := by
  have hk1 : 0 < k + 1 := by positivity
  have hRatio : 0 < (k + 1) / k := div_pos hk1 hk
  have hInverse : 0 < k / (k + 1) := div_pos hk hk1
  have hup := Real.log_le_sub_one_of_pos hRatio
  have hlow := Real.log_le_sub_one_of_pos hInverse
  rw [Real.log_div hk1.ne' hk.ne'] at hup
  rw [Real.log_div hk.ne' hk1.ne'] at hlow
  have hR : (k + 1) / k - 1 = k⁻¹ := by field_simp <;> ring
  have hI : k / (k + 1) - 1 = -(k + 1)⁻¹ := by field_simp <;> ring
  rw [hR] at hup
  rw [hI] at hlow
  exact ⟨by linarith, hup⟩

theorem harmonicClockError : HarmonicClockError := by
  intro N n hN hNn
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hnreal (m : ℕ) (hm : N ≤ m) : 0 < (m : ℝ) :=
    hNreal.trans_le (by exact_mod_cast hm)
  have claim (m : ℕ) (hm : N ≤ m) :
      0 ≤ (∑ k ∈ Finset.Ico N m, (k : ℝ)⁻¹) -
        (Real.log (m : ℝ) - Real.log N) ∧
      (∑ k ∈ Finset.Ico N m, (k : ℝ)⁻¹) -
        (Real.log (m : ℝ) - Real.log N) ≤ (N : ℝ)⁻¹ - (m : ℝ)⁻¹ := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hb := logarithmic_step_bounds (m : ℝ) (hnreal m hm)
      rw [Finset.sum_Ico_succ_top hm]
      push_cast
      exact ⟨by linarith [ih.1, hb.2], by linarith [ih.2, hb.1]⟩
  rw [Real.log_div (hnreal n hNn).ne' hNreal.ne']
  exact claim n hNn

private theorem log_floor_error (a : ℝ) (ha : 1 ≤ a) :
    0 ≤ Real.log a - Real.log (⌊a⌋₊ : ℝ) ∧
      Real.log a - Real.log (⌊a⌋₊ : ℝ) ≤ (⌊a⌋₊ : ℝ)⁻¹ := by
  let b : ℝ := (⌊a⌋₊ : ℕ)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 : 0 < b := by
    change 0 < (⌊a⌋₊ : ℝ)
    exact_mod_cast (Nat.floor_pos.mpr ha)
  have hba : b ≤ a := Nat.floor_le ha0.le
  have hab : a < b + 1 := Nat.lt_floor_add_one a
  have hu := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  rw [Real.log_div ha0.ne' hb0.ne'] at hu
  have hcmp : a / b - 1 ≤ b⁻¹ := by
    have hdiv : a / b ≤ (b + 1) / b := div_le_div_of_nonneg_right hab.le hb0.le
    rw [add_div, div_self hb0.ne', one_div] at hdiv
    linarith
  exact ⟨sub_nonneg.mpr (Real.log_le_log hb0 hba), hu.trans hcmp⟩

theorem geometricBoundaryError : GeometricBoundaryError := by
  intro N j T hN hT
  let x : ℝ := (N : ℝ) * Real.exp ((j : ℝ) * T)
  let n : ℕ := ⌊x⌋₊
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hx : 1 ≤ x := by
    have hexp : 1 ≤ Real.exp ((j : ℝ) * T) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg j) hT.le)
    calc
      1 ≤ (N : ℝ) := hN1
      _ ≤ x := by
        simpa only [x, mul_one] using mul_le_mul_of_nonneg_left hexp hN0.le
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.floor_pos.mpr hx)
  have h := log_floor_error x hx
  have hlog : Real.log x = Real.log (N : ℝ) + (j : ℝ) * T := by
    dsimp only [x]
    rw [Real.log_mul hN0.ne' (Real.exp_pos _).ne', Real.log_exp]
  change 0 ≤ (j : ℝ) * T - Real.log ((n : ℝ) / N) ∧
    (j : ℝ) * T - Real.log ((n : ℝ) / N) ≤ (n : ℝ)⁻¹
  rw [Real.log_div hn0.ne' hN0.ne']
  rw [hlog] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end ForsytheCG
