module

public import RestartedCG.PrescribedFundamentalPairUniqueStatement

@[expose] public section


namespace ForsytheCG

theorem prescribedFundamentalPairUnique : PrescribedFundamentalPairUnique := by
  intro R _ _ _ A X₁ Y₁ X₂ Y₂ h₁ h₂ hX₁ hX₂ hY₁ hInv₁ hInv₂
  have hDerivative (t : ℝ) : HasDerivAt (fun r ↦ Y₁ r*X₂ r) 0 t := by
    have h := (hY₁ t).mul (hX₂ t)
    apply h.congr_deriv
    rw [neg_mul,mul_assoc,neg_add_cancel]
  have hY₀ := (hInv₁ 0).1
  rw [h₁,one_mul] at hY₀
  have hConstant (t : ℝ) : Y₁ t*X₂ t = 1 := by
    have h := is_const_of_deriv_eq_zero (fun r ↦ (hDerivative r).differentiableAt)
      (fun r ↦ (hDerivative r).deriv) t 0
    change Y₁ t*X₂ t = Y₁ 0*X₂ 0 at h
    rwa [hY₀,h₂,mul_one] at h
  have hX : X₁ = X₂ := by
    funext t
    symm
    calc
      X₂ t = (X₁ t*Y₁ t)*X₂ t := by rw [(hInv₁ t).1,one_mul]
      _ = X₁ t := by rw [mul_assoc,hConstant t,mul_one]
  refine ⟨hX,?_⟩
  funext t
  calc
    Y₁ t = Y₁ t*(X₂ t*Y₂ t) := by rw [hInv₂ t,mul_one]
    _ = Y₂ t := by rw [← mul_assoc,hConstant t,one_mul]

end ForsytheCG
