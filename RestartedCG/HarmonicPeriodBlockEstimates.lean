module

public import RestartedCG.HarmonicPeriodBlockEstimatesStatement
public import RestartedCG.HarmonicClock
public import RestartedCG.IntegerPeriodBoundaries

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

private theorem harmonicBlockClock_eq (m k : ℕ) :
    eulerBlockTime (fun i : ℕ ↦ ((m + i : ℕ) : ℝ)⁻¹) k =
      ∑ i ∈ Finset.Ico m (m + k), (i : ℝ)⁻¹ := by
  induction k with
  | zero => simp [eulerBlockTime]
  | succ k ih =>
    unfold eulerBlockTime at *
    rw [Finset.sum_range_succ, ih, Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right m k)]

theorem harmonicPeriodBlockEstimates : HarmonicPeriodBlockEstimates := by
  intro N T ρ hN hT hρT hρ1 hGap b j m l h
  have hN0 : 0 < N := by omega
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN0
  obtain ⟨hb₀, hb, _⟩ := integerPeriodBoundaries N T hT hGap
  have hb0 : b 0 = N := hb₀
  have hbN (k : ℕ) : N ≤ b k := by
    rw [← hb0]
    exact hb.monotone (Nat.zero_le _)
  have hmN : N ≤ m := hbN j
  have hm₀ : 0 < m := hN0.trans_le hmN
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm₀
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hN.trans hmN)
  have hmInv : (m : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ hmreal (by norm_num : (0 : ℝ) < 2)).2 hm2
  have hR0 : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hmreal.le
  have hR1 : (m : ℝ)⁻¹ ≤ 1 := hmInv.trans (by norm_num)
  let m' := b (j + 1)
  have hml : m + l = m' := Nat.add_sub_of_le (hb.monotone (Nat.le_succ j))
  have hm'real : 0 < (m' : ℝ) := by
    exact_mod_cast hN0.trans_le (hbN (j + 1))
  have hStep (i : ℕ) : 0 ≤ h i ∧ h i ≤ (m : ℝ)⁻¹ := by
    have hh : (m : ℝ) ≤ ((m + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m i
    have hh0 := hmreal.trans_le hh
    exact ⟨inv_nonneg.mpr hh0.le, (inv_le_inv₀ hh0 hmreal).2 hh⟩
  let a := (N : ℝ) * Real.exp ((j : ℝ) * T)
  have ha : 2 ≤ a :=
    (show (2 : ℝ) ≤ (N : ℝ) from by exact_mod_cast hN).trans (by
      simpa only [a, mul_one] using
        mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ (j : ℝ) * T)) hNreal.le)
  have haFloor : a / 2 ≤ (m : ℝ) := by
    have ha' := Nat.lt_floor_add_one a
    change a < (m : ℝ) + 1 at ha'
    linarith
  have hGeom : (m : ℝ)⁻¹ ≤ (2 / (N : ℝ)) * ρ ^ j := by
    have hexp : Real.exp (-(j : ℝ) * T) ≤ ρ ^ j := by
      have hpow := pow_le_pow_left₀ (Real.exp_pos (-T)).le hρT.le j
      rw [← Real.exp_nat_mul] at hpow
      simpa only [mul_neg, neg_mul] using hpow
    calc
      (m : ℝ)⁻¹ ≤ (a / 2)⁻¹ := (inv_le_inv₀ hmreal (by positivity)).2 haFloor
      _ = 2 / (N : ℝ) * Real.exp (-(j : ℝ) * T) := by
        rw [neg_mul, Real.exp_neg]
        dsimp only [a]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hErr (i : ℕ) :
      0 ≤ eulerBlockTime h i - Real.log (((m + i : ℕ) : ℝ) / m) ∧
        eulerBlockTime h i - Real.log (((m + i : ℕ) : ℝ) / m) ≤
          (m : ℝ)⁻¹ - ((m + i : ℕ) : ℝ)⁻¹ := by
    rw [show eulerBlockTime h i = ∑ z ∈ Finset.Ico m (m + i), (z : ℝ)⁻¹ from harmonicBlockClock_eq m i]
    exact harmonicClockError m (m + i) hm₀ (Nat.le_add_right _ _)
  have hPrefix (i : ℕ) : |eulerBlockTime h i - Real.log (((m + i : ℕ) : ℝ) / m)| ≤ (m : ℝ)⁻¹ := by
    rw [abs_of_nonneg (hErr i).1]
    exact (hErr i).2.trans (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _)))
  obtain ⟨hj0, hj1⟩ := geometricBoundaryError N j T hN0 hT
  obtain ⟨hj'0, hj'1⟩ := geometricBoundaryError N (j + 1) T hN0 hT
  have hLog : Real.log ((m' : ℝ) / m) =
      Real.log ((m' : ℝ) / N) - Real.log ((m : ℝ) / N) := by
    rw [Real.log_div hm'real.ne' hmreal.ne', Real.log_div hm'real.ne' hNreal.ne',
      Real.log_div hmreal.ne' hNreal.ne']
    ring
  have hE : |eulerBlockTime h l - T| ≤ 2 * (m : ℝ)⁻¹ := by
    obtain ⟨hE0, hE1⟩ := hErr l
    rw [hml, hLog] at hE0 hE1
    change 0 ≤ (j : ℝ) * T - Real.log ((m : ℝ) / N) at hj0
    change (j : ℝ) * T - Real.log ((m : ℝ) / N) ≤ (m : ℝ)⁻¹ at hj1
    change 0 ≤ ((j + 1 : ℕ) : ℝ) * T - Real.log ((m' : ℝ) / N) at hj'0
    change ((j + 1 : ℕ) : ℝ) * T - Real.log ((m' : ℝ) / N) ≤ (m' : ℝ)⁻¹ at hj'1
    push_cast at hj'0 hj'1
    rw [abs_le]
    constructor
    · have hSmall : (m' : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := (inv_le_inv₀ hm'real hmreal).2
        (by exact_mod_cast hb.monotone (Nat.le_succ j))
      linarith [hR0]
    · linarith [inv_nonneg.mpr hm'real.le]
  have hWithin : eulerBlockTime h l ≤ T + 1 := by
    have hLE := (abs_le.1 hE).2
    norm_num at hmInv
    linarith
  exact ⟨hmN, ⟨hR0, hR1⟩, hGeom, hStep, fun i _ ↦ hPrefix i, hWithin, hE⟩

end ForsytheCG
