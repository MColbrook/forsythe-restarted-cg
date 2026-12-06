module

public import RestartedCG.PrescribedFourierModeAlgebraStatement

@[expose] public section


namespace ForsytheCG

private theorem omegaMode (ω : ℝ) (k : ℤ) :
    (ω : ℂ) * ((k : ℂ)*Complex.I) = fourierModeValue ω k := by
  apply Complex.ext <;> simp [fourierModeValue,Complex.mul_re,Complex.mul_im] <;> ring

private theorem omegaCentre (ω : ℝ) :
    fourierSpectrumValue ω 2 = fourierModeValue ω 1 := by
  apply Complex.ext <;> simp [fourierSpectrumValue,fourierSpectrumReal,fourierSpectrumImaginary,fourierModeValue]

private theorem omegaMode_conj (ω : ℝ) :
    star (fourierModeValue ω 1) = fourierModeValue ω (-1) := by
  apply Complex.ext <;> simp [fourierModeValue,Complex.conj_re,Complex.conj_im]

theorem prescribedFourierModeAlgebra : PrescribedFourierModeAlgebra := by
  intro E _ _ _ _ c hJprime
  let ω := c.d.omegaStar
  have hRS (r : ℝ) (x : E) : r • x = (r : ℂ) • x :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) r x
  have hScalar (u : ℤ → E) (k : ℤ) :
      ω • prescribedModeDerivative u k = fourierModeValue ω k • u k := by
    rw [prescribedModeDerivative,hRS,smul_smul,omegaMode]
  have hMinus : c.J (c.conjugate c.v) = fourierModeValue ω (-1) • c.conjugate c.v := by
    rw [← c.conjugate_J,c.J_v,c.conjugate_smul,omegaCentre,omegaMode_conj]
  refine ⟨?_,?_⟩
  · intro k
    rw [hScalar]
    by_cases h₁ : k = 1
    · subst k
      simpa [prescribedModeCoefficients,omegaCentre,ω] using c.J_v.symm
    · by_cases hn : k = -1
      · subst k
        simpa [prescribedModeCoefficients,h₁] using hMinus.symm
      · simp only [prescribedModeCoefficients,if_neg h₁,if_neg hn,smul_zero,map_zero]
  · intro h μ ν k
    rw [hScalar]
    change fourierModeValue ω k • h k-c.J (h k) -
      μ • c.Jprime (prescribedModeCoefficients c k) +
      ν • prescribedModeDerivative (prescribedModeCoefficients c) k = _
    simp only [ω,augmentedFourierApply,augmentedFourierZ,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,prescribedModeDerivative]
    by_cases h₁ : k = 1
    · subst k
      simp only [prescribedModeCoefficients,if_true,if_pos (show (1 : ℤ) = 1 by rfl),
        Int.cast_one,one_mul,hRS,smul_smul]
      rw [mul_comm (ν : ℂ) Complex.I]
      abel
    · by_cases hn : k = -1
      · subst k
        simp only [prescribedModeCoefficients,if_neg h₁,if_true,if_pos (show (-1 : ℤ) = -1 by rfl),
          Int.cast_neg,Int.cast_one,neg_mul,one_mul,hRS,smul_smul,
          c.conjugate_sub,c.conjugate_smul,hJprime,star_mul,Complex.star_def,
          Complex.conj_ofReal,Complex.conj_I]
        rw [mul_comm (ν : ℂ) (-Complex.I)]
        abel
      · simp only [prescribedModeCoefficients,if_neg h₁,if_neg hn,map_zero,smul_zero,sub_zero,add_zero]

end ForsytheCG
