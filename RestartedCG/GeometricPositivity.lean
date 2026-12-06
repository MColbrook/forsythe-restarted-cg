module

public import RestartedCG.GeometricPositivityStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

theorem geometricErrorPreservesPositivity : GeometricErrorPreservesPositivity := by
  intro u θ hθ hθ1 hu hRatio
  obtain ⟨ρ, hθρ, hρ1⟩ := exists_between hθ1
  have hρ : 0 < ρ := hθ.trans_lt hθρ
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hRatio).1 ρ hρ1)
  have hlower (k : ℕ) : u N * ρ ^ k ≤ u (N + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hStep : ρ * u (N + k) ≤ u (N + k + 1) :=
        (le_div_iff₀ (hu _)).1 (hN (N + k) (Nat.le_add_right _ _)).le
      rw [pow_succ, Nat.add_succ]
      calc
        u N * (ρ ^ k * ρ) = ρ * (u N * ρ ^ k) := by ring
        _ ≤ ρ * u (N + k) := mul_le_mul_of_nonneg_left ih hρ.le
        _ ≤ u (N + k + 1) := hStep
  have hGeometric : Tendsto (fun k : ℕ ↦ (θ / ρ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hθ hρ.le)
      ((div_lt_one hρ).2 hθρ)
  have hUpper : Tendsto (fun k : ℕ ↦ (θ ^ N / u N) * (θ / ρ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := θ ^ N / u N)).mul hGeometric
  have hDecay : Tendsto (fun n ↦ θ ^ n / u n) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat N).1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper ?_ ?_
    · intro k
      exact div_nonneg (pow_nonneg hθ _) (hu _).le
    · intro k
      change θ ^ (k + N) / u (k + N) ≤ (θ ^ N / u N) * (θ / ρ) ^ k
      rw [Nat.add_comm k N]
      calc
        θ ^ (N + k) / u (N + k) ≤ θ ^ (N + k) / (u N * ρ ^ k) :=
          div_le_div_of_nonneg_left (pow_nonneg hθ _) (mul_pos (hu N) (pow_pos hρ _))
            (hlower k)
        _ = (θ ^ N / u N) * (θ / ρ) ^ k := by
          rw [pow_add, div_pow, div_mul_div_comm]
  refine ⟨hDecay, ?_⟩
  intro z C hz
  have hSmall : Tendsto (fun n ↦ C * (θ ^ n / u n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul hDecay
  filter_upwards [hz, hSmall.eventually_lt_const zero_lt_one] with n he hs
  have h : C * θ ^ n < u n := by
    rw [← mul_div_assoc] at hs
    exact (div_lt_one (hu n)).1 hs
  have hNeg := neg_le_abs (z n - u n)
  linarith

end ForsytheCG
