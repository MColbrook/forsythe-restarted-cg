module

public import RestartedCG.QuarticExampleReciprocalDerivativesStatement

@[expose] public section


namespace ForsytheCG

theorem prescribedReciprocalDerivativeBounds : PrescribedReciprocalDerivativeBounds := by
  intro x hx k hk
  have hδ : 0 < supplementDyadic (-209) := zpow_pos (by norm_num) _
  have hinv : |x|⁻¹ ≤ supplementDyadic 209 := by
    have hh := (inv_le_inv₀ (hδ.trans hx) hδ).mpr hx.le
    simpa [supplementDyadic, ← zpow_neg] using hh
  have hD : 1 ≤ supplementDyadic 209 := by
    change (1 : ℝ) ≤ (2 : ℝ) ^ (209 : ℤ)
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hpow : |x|⁻¹ ^ (k + 1) ≤ supplementDyadic 1254 := by
    apply (pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hinv _).trans
    apply (pow_le_pow_right₀ hD (show k + 1 ≤ 6 by omega)).trans
    unfold supplementDyadic
    rw [← zpow_natCast, ← zpow_mul]
    exact le_rfl
  have heq := iteratedDerivWithin_one_div (𝕜 := ℝ) k isOpen_univ (Set.mem_univ x)
  rw [iteratedDerivWithin_univ] at heq
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, heq]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  rw [show (-1 : ℤ) - (k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, abs_zpow, zpow_neg,
    zpow_natCast, ← inv_pow]
  have hfac : (k.factorial : ℝ) ≤ supplementDyadic 7 := by
    apply (show (k.factorial : ℝ) ≤ (Nat.factorial 5 : ℝ) by exact_mod_cast Nat.factorial_le hk).trans
    norm_num [supplementDyadic, Nat.factorial]
  apply (mul_le_mul hfac hpow (by positivity) (zpow_pos (by norm_num) _).le).trans_lt
  have hb : supplementDyadic 7 * supplementDyadic 1254 = supplementDyadic 1261 := by
    unfold supplementDyadic
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl
  rw [hb]
  exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

end ForsytheCG