module

public import RestartedCG.QuarticExampleWeightedDerivativeStatement

@[expose] public section


open scoped BigOperators ContDiff

namespace ForsytheCG

theorem prescribedWeightedDerivativeProduct : PrescribedWeightedDerivativeProduct := by
  intro E _ _ f g s x n C₁ C₂ R₁ R₂ hf hg hs hx hC₁ hC₂ hR₁ hR₂ hF hG j hj
  apply (norm_iteratedFDerivWithin_mul_le hf hg hs hx (by exact_mod_cast hj)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (C₁ * R₁ ^ i) * (C₂ * R₂ ^ (j - i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      apply mul_le_mul _ (hG _ ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (hF i (hij.trans hj)) (by positivity)
    _ = _ := by
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end ForsytheCG