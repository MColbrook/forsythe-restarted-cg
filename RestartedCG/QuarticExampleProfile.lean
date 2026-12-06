module

public import RestartedCG.QuarticExampleProfileStatement
public import RestartedCG.QuarticExampleSobolev

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

theorem prescribedFourierProfileBound : PrescribedFourierProfileBound := by
  intro E _ _ _ coeff v vConj hcoeff hball hconj hv τ ε s hε hs₀ hs₁
  dsimp only
  let D := supplementDyadic 30000
  let A := supplementDyadic (-500000000)
  let z : ℂ := (τ : ℂ) * Complex.I
  let phase (k : ℤ) := Complex.exp ((k : ℂ) * z)
  let h := ∑' k : ℤ, phase k • coeff k
  let ψ := Complex.exp z • v + Complex.exp (-z) • vConj
  let W := ψ + h
  have hphase (k : ℤ) : ‖phase k‖ = 1 := by
    simp [phase, z, Complex.norm_exp, Complex.mul_re]
  have hz (a : ℂ) (ha : a.re = 0) : ‖Complex.exp a‖ = 1 := by
    rw [Complex.norm_exp, ha, Real.exp_zero]
  have hψ : ‖ψ‖ ≤ 2 * ‖v‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, hz z (by simp [z, Complex.mul_re]),
      hz (-z) (by simp [z, Complex.mul_re]), hconj]
    simp only [one_mul, two_mul, le_refl]
  have hb : supplementDyadic (-350000000) ≤ 1 := by
    change (2 : ℝ) ^ (-350000000 : ℤ) ≤ 1
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hD : 1 ≤ D := by
    change 1 ≤ (2 : ℝ) ^ (30000 : ℤ)
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hsmall : ‖h‖ ≤ 1 :=
    ((prescribedFourierSobolevBound E coeff hcoeff phase hphase).2.trans hball).trans hb
  have hW : ‖W‖ < supplementDyadic 30002 := by
    have hcap : 4 * D = supplementDyadic 30002 := by
      change 4 * (2 : ℝ) ^ (30000 : ℤ) = (2 : ℝ) ^ (2 + 30000 : ℤ)
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num only [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
    apply (norm_add_le _ _).trans_lt
    apply (add_le_add hψ hsmall).trans_lt
    rw [← hcap]
    linarith only [hv, hD]
  have hsA : |s * ε| ≤ A := by
    rw [abs_mul, abs_of_nonneg hs₀]
    simpa only [one_mul] using mul_le_mul hs₁ hε (abs_nonneg _) zero_le_one
  change ‖W‖ < _ ∧ ‖((s * ε : ℝ) : ℂ) • W‖ < _
  refine ⟨hW, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ A * ‖W‖ := mul_le_mul_of_nonneg_right hsA (norm_nonneg _)
    _ < A * supplementDyadic 30002 :=
      mul_lt_mul_of_pos_left hW (zpow_pos (by norm_num) _)
    _ = supplementDyadic (-499969998) := by
      change (2 : ℝ) ^ (-500000000 : ℤ) * 2 ^ (30002 : ℤ) = 2 ^ (-499969998 : ℤ)
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rfl
    _ < _ := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

end ForsytheCG