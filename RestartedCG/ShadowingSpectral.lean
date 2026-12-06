module

public import RestartedCG.ShadowingSpectralStatement

@[expose] public section


namespace RestartedCG

open Filter
open scoped BigOperators

theorem shadowingSpectral : shadowingSpectralStatement := by
  intro A _ _ _ a r hr hrad
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually_lt_const hrad)
  let C : ℝ := 1 + ∑ i ∈ Finset.range (N + 1), ‖a ^ i‖ / r ^ i
  have hC : 1 ≤ C := by
    dsimp only [C]
    have hsum : 0 ≤ ∑ i ∈ Finset.range (N + 1), ‖a ^ i‖ / r ^ i :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    linarith
  refine ⟨C, hC, fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · apply (div_le_iff₀ (pow_pos hr n)).mp
    calc
      ‖a ^ n‖ / r ^ n ≤ ∑ i ∈ Finset.range (N + 1), ‖a ^ i‖ / r ^ i :=
        Finset.single_le_sum (f := fun i : ℕ ↦ ‖a ^ i‖ / r ^ i)
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr hn)
      _ ≤ C := le_add_of_nonneg_left zero_le_one
  · have hn₀ : n ≠ 0 := by omega
    have hroot : ‖a ^ n‖ ^ (1 / (n : ℝ)) < r :=
      (ENNReal.ofReal_lt_ofReal_iff hr).mp (hN n (by omega))
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hroot.le n
    rw [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hn₀] at hpow
    exact hpow.trans (le_mul_of_one_le_left (by positivity) hC)

end RestartedCG

#print axioms RestartedCG.shadowingSpectral
