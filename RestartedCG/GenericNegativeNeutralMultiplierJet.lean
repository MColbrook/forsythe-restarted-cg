module

public import RestartedCG.GenericNegativeNeutralMultiplierJetStatement

@[expose] public section


namespace RestartedCG

theorem genericNegativeNeutralMultiplierJet : GenericNegativeNeutralMultiplierJet := by
  intro F ν C c Cdot Δh Hdot u ddh L M hc hF₀ hν₀ hC₀ hF hν hC
  have hN0 : ν 0 * C 0 ≠ 0 := by rw [hν₀, hC₀]; exact mul_ne_zero hc.ne' hc.ne'
  have hM0 : M 0 = 1 := by
    dsimp only [M]
    rw [hF₀, hν₀, hC₀]
    field_simp [hc.ne']
  have hM := (hF.pow 2).div (hν.mul hC) hN0
  have hM' : HasDerivAt M L 0 := by
    refine hM.congr_deriv ?_
    dsimp only [L, Pi.pow_apply, Pi.mul_apply]
    rw [hF₀, hν₀, hC₀]
    field_simp [hc.ne']
    ring
  refine ⟨hM0, hM', ?_⟩
  have hLog := (Real.hasDerivAt_log (show M 0 ≠ 0 by rw [hM0]; norm_num)).comp 0 hM'
  simpa only [Function.comp_def, hM0, inv_one, one_mul] using hLog

end RestartedCG
