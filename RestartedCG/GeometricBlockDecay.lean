module

public import RestartedCG.GeometricBlockDecayStatement

@[expose] public section


namespace ForsytheCG

theorem geometricBlockDecay : GeometricBlockDecay := by
  intro N j n T ρ hN hT hρT hρ1 m m' hmn hnm' η
  have hN2 : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := by linarith
  have hρ : 0 < ρ := (Real.exp_pos _).trans hρT
  have hη : 0 < η := div_pos (neg_pos.mpr (Real.log_neg hρ hρ1)) hT
  have hηT : η * T = -Real.log ρ := div_mul_cancel₀ _ hT.ne'
  let a := (N : ℝ) * Real.exp ((j : ℝ) * T)
  let a' := (N : ℝ) * Real.exp ((j + 1 : ℕ) * T)
  have ha₂ : 2 ≤ a :=
    hN2.trans (by
      simpa only [a, mul_one] using
        mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ (j : ℝ) * T)) hN₀.le)
  have ha₀ : 0 < a := by linarith
  have ha'₀ : 0 < a' := mul_pos hN₀ (Real.exp_pos _)
  have hLower : a / 2 ≤ (m : ℝ) := by
    have ha := Nat.lt_floor_add_one a
    change a < (m : ℝ) + 1 at ha
    linarith
  have hm₀ : 0 < (m : ℝ) := by linarith
  have hn₀ : 0 < (n : ℝ) := hm₀.trans_le (by exact_mod_cast hmn)
  have hUpper : (n : ℝ) ≤ a' := by
    have hnLe : (n : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hnm'
    exact hnLe.trans (Nat.floor_le ha'₀.le)
  have hLog := Real.log_le_log hn₀ hUpper
  change Real.log (n : ℝ) ≤ Real.log ((N : ℝ) * Real.exp ((j + 1 : ℕ) * T)) at hLog
  rw [Real.log_mul hN₀.ne' (Real.exp_pos _).ne', Real.log_exp, Nat.cast_add, Nat.cast_one] at hLog
  have hpow : ρ ^ j = Real.exp ((j : ℝ) * Real.log ρ) := by
    rw [Real.exp_nat_mul, Real.exp_log hρ]
  have hRate : ρ ^ j ≤ ((N : ℝ) * Real.exp T) ^ η * (n : ℝ) ^ (-η) := by
    rw [hpow, Real.rpow_def_of_pos (mul_pos hN₀ (Real.exp_pos _)),
      Real.rpow_def_of_pos hn₀, ← Real.exp_add, Real.exp_le_exp]
    rw [Real.log_mul hN₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    calc
      (j : ℝ) * Real.log ρ = η * (-(j : ℝ) * T) := by
        have hs : Real.log ρ = -(η * T) := by linarith only [hηT]
        rw [hs]
        ring
      _ ≤ η * (Real.log (N : ℝ) + T - Real.log (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hη.le
        linarith
      _ = _ := by ring
  have hLogρ : -T < Real.log ρ := by simpa using Real.log_lt_log (Real.exp_pos _) hρT
  have hExp : Real.exp (-(j : ℝ) * T) ≤ ρ ^ j := by
    rw [hpow, Real.exp_le_exp, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left hLogρ.le (Nat.cast_nonneg j)
  have hInv : (m : ℝ)⁻¹ ≤ (2 / (N : ℝ)) * ρ ^ j := by
    calc
      (m : ℝ)⁻¹ ≤ (a / 2)⁻¹ := (inv_le_inv₀ hm₀ (by positivity)).2 hLower
      _ = (2 / (N : ℝ)) * Real.exp (-(j : ℝ) * T) := by
        rw [neg_mul, Real.exp_neg]
        dsimp [a]
        field_simp
      _ ≤ (2 / (N : ℝ)) * ρ ^ j := mul_le_mul_of_nonneg_left hExp (by positivity)
  refine ⟨hη, ?_⟩
  calc
    ρ ^ j + (m : ℝ)⁻¹ ≤ (1 + 2 / (N : ℝ)) * ρ ^ j := by linarith
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hRate (by positivity)

end ForsytheCG
