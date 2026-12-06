module

public import RestartedCG.AffineFrequencyDifferentialStatement

@[expose] public section


namespace ForsytheCG

theorem affineFrequencyDifferential : AffineFrequencyDifferential := by
  intro X Y _ _ _ _ ν V₁ V₀ ω F D hν hV
  constructor
  · intro x
    exact (ν.hasFDerivAt.const_add ω).smul (V₁.hasFDerivAt.const_add V₀)
  · intro x y
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (norm_nonneg _))
    intro u
    have hCap {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        (A : X →L[ℝ] Z) (hA : ‖A‖ ≤ 1) (x : X) : ‖A x‖ ≤ ‖x‖ :=
      (A.le_opNorm _).trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have he : (D y-D x) u = ν (y-x) • V₁ u + ν u • V₁ (y-x) := by
      simp only [D, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,map_sub,sub_smul,add_smul,
        smul_add,smul_sub]
      abel
    rw [he]
    calc
      _ ≤ ‖ν (y-x) • V₁ u‖ + ‖ν u • V₁ (y-x)‖ := norm_add_le _ _
      _ ≤ ‖y-x‖*‖u‖ + ‖u‖*‖y-x‖ := by
        rw [norm_smul,norm_smul]
        exact add_le_add
          (mul_le_mul (hCap ν hν _) (hCap V₁ hV _) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (hCap ν hν _) (hCap V₁ hV _) (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring

end ForsytheCG
