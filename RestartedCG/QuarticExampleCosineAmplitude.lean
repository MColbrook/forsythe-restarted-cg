module

public import RestartedCG.QuarticExampleCosineAmplitudeStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

theorem prescribedPhysicalCosineAmplitude : PrescribedPhysicalCosineAmplitude := by
  intro A Ω ε hA hΩ hFourier
  dsimp only
  let f (θ : ℝ) : ℂ := fourier (-1) (θ : PrescribedPeriodCircle) • (A (θ : PrescribedPeriodCircle) : ℂ)
  have hCont : Continuous f :=
    ((map_continuous (fourier (-1))).comp (AddCircle.continuous_mk' _)).smul
      ((Complex.continuous_ofReal.comp hA).comp (AddCircle.continuous_mk' _))
  have hφ (θ : ℝ) : (fourier (-1) (θ : PrescribedPeriodCircle)).re = Real.cos θ := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    rw [fourier_coe_apply]
    have h : 2 * ↑Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) = -(θ : ℂ) * Complex.I := by
      push_cast
      field_simp <;> ring
    rw [h, Complex.exp_re]
    simp [Complex.mul_re, Complex.mul_im]
  have hIntegrand (θ : ℝ) : Complex.reCLM (f θ) =
      A (θ : PrescribedPeriodCircle) * Real.cos θ := by
    change (fourier (-1) (θ : PrescribedPeriodCircle) * (A (θ : PrescribedPeriodCircle) : ℂ)).re = _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hφ]
    exact mul_comm _ _
  have hTake := congrArg Complex.reCLM hFourier
  rw [fourierCoeff_eq_intervalIntegral _ 1 0] at hTake
  simp only [zero_add, map_smul, Complex.reCLM_apply, Complex.ofReal_re] at hTake
  change (1 / (2 * Real.pi)) • Complex.reCLM (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) = ε at hTake
  rw [← Complex.reCLM.intervalIntegral_comp_comm (hCont.intervalIntegrable _ _)] at hTake
  have hArg (θ : ℝ) : Ω * (2 * Real.pi / Ω * θ / (2 * Real.pi)) = θ := by
    field_simp [hΩ.ne', Real.pi_pos.ne']
  simpa only [hIntegrand, hArg, smul_eq_mul, one_div] using hTake

end ForsytheCG

#print axioms ForsytheCG.prescribedPhysicalCosineAmplitude
