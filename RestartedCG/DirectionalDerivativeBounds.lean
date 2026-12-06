module

public import RestartedCG.DirectionalDerivativeBoundsStatement

@[expose] public section


open Set

namespace ForsytheCG

theorem continuousLinearMap_norm_le_of_unit {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : X →L[ℝ] Z) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ u, ‖u‖ ≤ 1 → ‖L u‖ ≤ C) : ‖L‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ ≤ 1 := by
      change ‖‖x‖⁻¹ • x‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have he : ‖x‖ • u = x := by
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
    calc
      _ = ‖x‖*‖L u‖ := by nth_rw 1 [← he]; rw [map_smul,norm_smul,Real.norm_of_nonneg hpos.le]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (h u hu) hpos.le).trans_eq (mul_comm _ _)

theorem directionalDerivativeBounds : DirectionalDerivativeBounds := by
  intro X Z _ _ _ _ S L K C hS hC hDer hCap x hx y hy
  apply continuousLinearMap_norm_le_of_unit (L y-L x) (C*‖y-x‖) (mul_nonneg hC (norm_nonneg _))
  intro u hu
  have hK (a : X) (ha : a ∈ S) : ‖K a u‖ ≤ C :=
    continuousLinearMap_norm_le_of_unit (K a u) C hC (fun v hv ↦ hCap a ha u v hu hv)
  exact hS.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun a ha ↦ hDer a ha u hu) hK hx hy

end ForsytheCG
