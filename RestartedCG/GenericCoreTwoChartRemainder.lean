module

public import RestartedCG.GenericCoreTwoChartRemainderStatement

@[expose] public section


namespace RestartedCG

theorem genericCoreTwoChartRemainder : GenericCoreTwoChartRemainder := by
  intro E _ _ U₀ U₁ U₂ R₀ R₁ B₀ B₁ B₂ V₀ V₁ hU₁ hU₂ hB₁ hB₂
  have hU : U₁ = U₀ * (1+U₀*R₀) := by
    linear_combination hU₁
  constructor
  · calc
      _ = (U₁-U₀)+(U₂-U₁) := by ring
      _ = _ := by rw [hU₁, hU₂, hU]; ring
  · calc
      _ = (B₁-B₀)+(B₂-B₁) := by abel
      _ = _ := by rw [hB₁, hB₂, hU, mul_pow, smul_add, smul_smul]

end RestartedCG
