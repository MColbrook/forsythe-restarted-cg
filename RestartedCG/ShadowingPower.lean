module

public import RestartedCG.ShadowingPowerStatement

@[expose] public section


namespace RestartedCG

theorem shadowingPower : shadowingPowerStatement := by
  intro E _ _ L P Q U f ρ θ C B hρ hθ hC _hB hf hL hU
  constructor
  · intro j i hij
    have hExp : ρ * (ρ ^ (j - 1 - i) * ρ ^ i) = ρ ^ j := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    calc
      _ ≤ C * ρ * (ρ * θ) ^ (j - 1 - i) * ‖f i‖ := hL _ _
      _ ≤ C * ρ * (ρ * θ) ^ (j - 1 - i) * (B * ρ ^ i) :=
        mul_le_mul_of_nonneg_left (hf i) (by positivity)
      _ = (C * B) * (ρ * (ρ ^ (j - 1 - i) * ρ ^ i)) * θ ^ (j - 1 - i) := by
        rw [mul_pow]
        ring
      _ = _ := by rw [hExp]
  · intro j i
    have hCancel : (θ / ρ) ^ i * ρ ^ i = θ ^ i := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hρ.ne')]
    calc
      _ ≤ C * (θ / ρ) ^ i * ‖f (j + i)‖ := hU _ _
      _ ≤ C * (θ / ρ) ^ i * (B * ρ ^ (j + i)) :=
        mul_le_mul_of_nonneg_left (hf _) (by positivity)
      _ = (C * B) * ρ ^ j * ((θ / ρ) ^ i * ρ ^ i) := by rw [pow_add]; ring
      _ = _ := by rw [hCancel]

end RestartedCG

#print axioms RestartedCG.shadowingPower
