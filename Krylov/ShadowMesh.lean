module
public import Krylov.ShadowRates

@[expose] public section
namespace KrylovAnalysis

/-- Raising the reciprocal block-start index to a fractional power changes the
minimum admissible geometric rate from exp(-T) to exp(-Tβ). -/
theorem powerMesh (N j : ℕ) (T β ρ : ℝ) (hN : 2 ≤ N) (hT : 0 < T)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hcut : Real.exp (-T * β) ≤ ρ) :
    let m := ⌊(N : ℝ) * Real.exp ((j : ℝ) * T)⌋₊
    ((m : ℝ)⁻¹) ^ β ≤ (2 * ((N : ℝ)⁻¹) ^ β) * ρ ^ j := by
  intro m
  let a := (N : ℝ) * Real.exp ((j : ℝ) * T)
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ha : 2 ≤ a :=
    (show (2 : ℝ) ≤ (N : ℝ) from by exact_mod_cast hN).trans (by
      simpa only [a, mul_one] using
        mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ (j : ℝ) * T)) hNreal.le)
  have haFloor : a / 2 ≤ (m : ℝ) := by
    have hh := Nat.lt_floor_add_one a
    change a < (m : ℝ) + 1 at hh
    linarith
  have hm : 0 < (m : ℝ) := by linarith
  have hbase : (m : ℝ)⁻¹ ≤ (2 * (N : ℝ)⁻¹) * Real.exp (-(j : ℝ) * T) := by
    calc
      _ ≤ (a / 2)⁻¹ := (inv_le_inv₀ hm (by linarith)).2 haFloor
      _ = _ := by rw [neg_mul, Real.exp_neg]; dsimp only [a]; field_simp
  have hgeom : (Real.exp (-(j : ℝ) * T)) ^ β ≤ ρ ^ j := by
    rw [← Real.exp_mul, show -(j : ℝ) * T * β = (j : ℝ) * (-T * β) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hcut _
  have htwo : (2 : ℝ) ^ β ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1
  calc
    _ ≤ ((2 * (N : ℝ)⁻¹) * Real.exp (-(j : ℝ) * T)) ^ β :=
      Real.rpow_le_rpow (by positivity) hbase hβ.le
    _ = ((2 : ℝ) ^ β * ((N : ℝ)⁻¹) ^ β) * (Real.exp (-(j : ℝ) * T)) ^ β := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 * (N : ℝ)⁻¹) (Real.exp_pos _).le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ (N : ℝ)⁻¹)]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right htwo (by positivity)) hgeom
      (by positivity) (by positivity)

end KrylovAnalysis
