module

public import RestartedCG.PeriodicPhaseRoundingStatement
public import RestartedCG.HarmonicClock

@[expose] public section


namespace ForsytheCG

theorem periodicPhaseRounding : PeriodicPhaseRounding := by
  intro E _ γ T φ K N j n hT hN hn hPer hLip m
  have hp (a : ℝ) (k : ℕ) : γ (a + (k : ℝ) * T) = γ a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hPer (a + (k : ℝ) * T), ih]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < (m : ℝ) := by
    have he : 1 ≤ Real.exp ((j : ℝ) * T) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg j) hT.le)
    have hmBase : 1 ≤ (N : ℝ) * Real.exp ((j : ℝ) * T) := by
      calc
        1 ≤ (N : ℝ) := by exact_mod_cast hN
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left he hNr.le
    exact_mod_cast Nat.floor_pos.mpr hmBase
  obtain ⟨hShift₀, hShift⟩ := geometricBoundaryError N j T hN hT
  let a := Real.log ((n : ℝ) / m) + φ
  let b := Real.log ((n : ℝ) / N) + φ
  have hab : (a + (j : ℝ) * T) - b = (j : ℝ) * T - Real.log ((m : ℝ) / N) := by
    dsimp [a, b]
    rw [Real.log_div hnr.ne' hm.ne', Real.log_div hnr.ne' hNr.ne',
      Real.log_div hm.ne' hNr.ne']
    ring
  change dist (γ a) (γ b) ≤ K * (m : ℝ)⁻¹
  rw [← hp a j]
  calc
    dist (γ (a + (j : ℝ) * T)) (γ b) ≤ K * dist (a + (j : ℝ) * T) b :=
      hLip.dist_le_mul _ _
    _ ≤ _ := by
      rw [Real.dist_eq, hab, abs_of_nonneg hShift₀]
      exact mul_le_mul_of_nonneg_left hShift K.coe_nonneg

end ForsytheCG
