module

public import RestartedCG.UnipotentInverseStatement

@[expose] public section


namespace ForsytheCG

theorem unipotentInversePowers : UnipotentInversePowers := by
  intro R _ N hN
  let I : R := 1 - N + N ^ 2
  have hfour : N ^ 4 = 0 := by rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, hN, zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · calc
      I * (1 + N) = 1 + N ^ 3 := by dsimp [I]; noncomm_ring
      _ = 1 := by rw [hN, add_zero]
  · calc
      (1 + N) * I = 1 + N ^ 3 := by dsimp [I]; noncomm_ring
      _ = 1 := by rw [hN, add_zero]
  · intro n
    change ∃ c : ℕ, 2 * c = n * (n + 1) ∧
      I ^ n = 1 - (n : R) * N + (c : R) * N ^ 2
    induction n with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc, hpow⟩ := ih
      refine ⟨c + n + 1, ?_, ?_⟩
      · calc
          2 * (c + n + 1) = 2 * c + 2 * (n + 1) := by ring
          _ = (n + 1) * (n + 1 + 1) := by rw [hc]; ring
      · rw [pow_succ, hpow]
        push_cast
        calc
          (1 - (n : R) * N + (c : R) * N ^ 2) * I =
              1 - ((n : R) + 1) * N + ((c : R) + n + 1) * N ^ 2 -
                ((n : R) + c) * N ^ 3 + (c : R) * N ^ 4 := by
            dsimp [I]
            noncomm_ring
          _ = _ := by rw [hN, hfour, mul_zero, mul_zero, sub_zero, add_zero]

theorem unipotentInverseNormBound : UnipotentInverseNormBound := by
  intro R _ _ N hN n
  obtain ⟨c, hc, hpow⟩ := (unipotentInversePowers R N hN).2.2 n
  have hcCast : (2 : ℝ) * c = (n : ℝ) * (n + 1) := by exact_mod_cast hc
  have hcIdent : (c : ℝ) = (n : ℝ) * (n + 1) / 2 := by linarith
  have hnB : ‖(n : R) * N‖ ≤ (n : ℝ) * ‖N‖ := by
    rw [← nsmul_eq_mul]
    exact norm_nsmul_le
  have hcB : ‖(c : R) * N ^ 2‖ ≤ (c : ℝ) * ‖N‖ ^ 2 := by
    rw [← nsmul_eq_mul]
    exact (show ‖c • N ^ 2‖ ≤ (c : ℝ) * ‖N ^ 2‖ from norm_nsmul_le).trans <|
      mul_le_mul_of_nonneg_left (norm_pow_le N 2) (Nat.cast_nonneg c)
  calc
    ‖(1 - N + N ^ 2) ^ n‖ = ‖1 - (n : R) * N + (c : R) * N ^ 2‖ := by rw [hpow]
    _ ≤ ‖1 - (n : R) * N‖ + ‖(c : R) * N ^ 2‖ := norm_add_le _ _
    _ ≤ 1 + (n : ℝ) * ‖N‖ + (c : ℝ) * ‖N‖ ^ 2 := by
      refine add_le_add ((norm_sub_le _ _).trans ?_) hcB
      rw [norm_one]
      exact add_le_add le_rfl hnB
    _ = _ := by rw [hcIdent]

open Filter in
open scoped Topology in
theorem inverseBlockLength : InverseBlockLength := by
  intro C θ hθ hθ1
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hθ hθ1
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hθ hθ1
  have h1' : Tendsto (fun n : ℕ ↦ (n : ℝ) * θ ^ n) atTop (𝓝 0) := by
    simpa only [pow_one] using h1
  have hA : Tendsto (fun n : ℕ ↦ 2 * θ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h0
  have hB : Tendsto (fun n : ℕ ↦ (2 * C + C ^ 2) * ((n : ℝ) * θ ^ n)) atTop (𝓝 0) :=
    by simpa using (tendsto_const_nhds (x := 2 * C + C ^ 2)).mul h1'
  have hD : Tendsto (fun n : ℕ ↦ C ^ 2 * ((n : ℝ) ^ 2 * θ ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C ^ 2)).mul h2
  have hSum : Tendsto (fun n : ℕ ↦
      (2 * (1 + (n : ℝ) * C + ((n : ℝ) * (n + 1) / 2) * C ^ 2)) *
        θ ^ n) atTop (𝓝 0) := by
    have hEq := (hA.add hB).add hD
    rw [zero_add, zero_add] at hEq
    apply hEq.congr'
    exact .of_forall fun n ↦ by dsimp; ring
  have hEventually := (hSum.eventually_lt_const zero_lt_one).and (eventually_ge_atTop 1)
  exact (hEventually.mono fun _ hn ↦ ⟨hn.2, hn.1⟩).exists

end ForsytheCG
