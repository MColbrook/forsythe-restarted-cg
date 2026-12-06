module

public import RestartedCG.IntegerPeriodBoundariesStatement

@[expose] public section


namespace ForsytheCG

theorem integerPeriodBoundaries : IntegerPeriodBoundaries := by
  intro N T hT hN b
  have hb₀ : b 0 = N := by simp [b]
  let a (j : ℕ) : ℝ := (N : ℝ) * Real.exp ((j : ℝ) * T)
  have hStep (j : ℕ) : a j + 1 ≤ a (j + 1) := by
    have he : 1 ≤ Real.exp ((j : ℝ) * T) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg j) hT.le)
    calc
      a j + 1 ≤ a j + ((N : ℝ) * (Real.exp T - 1)) * Real.exp ((j : ℝ) * T) := by
        gcongr
        simpa only [one_mul] using mul_le_mul hN he zero_le_one
          (zero_le_one.trans hN)
      _ = a (j + 1) := by
        dsimp [a]
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add]
        ring
  have hb : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    intro j
    have hf : (b j : ℝ) ≤ a j := Nat.floor_le (by positivity)
    apply Nat.le_floor
    calc
      ((b j + 1 : ℕ) : ℝ) = (b j : ℝ) + 1 := by simp
      _ ≤ a j + 1 := by linarith only [hf]
      _ ≤ a (j + 1) := hStep j
  refine ⟨hb₀, hb, ?_⟩
  intro n hn
  have hEx : ∃ j, n < b j := ⟨n + 1, (Nat.lt_succ_self n).trans_le (hb.id_le _)⟩
  have hNotZero : Nat.find hEx ≠ 0 := by
    intro hz
    have hh := Nat.find_spec hEx
    rw [hz, hb₀] at hh
    exact hh.not_ge hn
  obtain ⟨j, hEq⟩ := Nat.exists_eq_succ_of_ne_zero hNotZero
  have hjMin : j < Nat.find hEx := by omega
  have hjUpper := Nat.find_spec hEx
  rw [hEq] at hjUpper
  exact ⟨j, not_lt.mp (Nat.find_min hEx hjMin), hjUpper⟩

end ForsytheCG
