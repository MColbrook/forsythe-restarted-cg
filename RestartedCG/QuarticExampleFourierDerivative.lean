module

public import RestartedCG.QuarticExampleFourierDerivativeStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

private theorem continuous_fourier_ext
    (F G : PrescribedPeriodCircle → ℂ) (hF : Continuous F) (hG : Continuous G)
    (h : ∀ k : ℤ, fourierCoeff F k = fourierCoeff G k) : F = G := by
  let m := @AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive
  let f : C(PrescribedPeriodCircle, ℂ) := ⟨F, hF⟩
  let g : C(PrescribedPeriodCircle, ℂ) := ⟨G, hG⟩
  let fLp := ContinuousMap.toLp 2 m ℂ f
  let gLp := ContinuousMap.toLp 2 m ℂ g
  have hf := ContinuousMap.coeFn_toLp m f (p := 2) (𝕜 := ℂ)
  have hg := ContinuousMap.coeFn_toLp m g (p := 2) (𝕜 := ℂ)
  have hLp : fLp = gLp := by
    apply (@fourierBasis (2 * Real.pi) prescribedPeriodPositive).repr.injective
    apply Subtype.ext
    funext k
    rw [fourierBasis_repr, fourierBasis_repr,
      congrFun (fourierCoeff_congr_ae hf) k, congrFun (fourierCoeff_congr_ae hg) k]
    exact h k
  apply (hF.ae_eq_iff_eq m hG).mp
  change (gLp : PrescribedPeriodCircle → ℂ) =ᵐ[m] G at hg
  rw [← hLp] at hg
  exact hf.symm.trans hg

private theorem constant_coefficient (c : ℂ) (k : ℤ) :
    fourierCoeff (fun _ : PrescribedPeriodCircle ↦ c) k = (Pi.single 0 c : ℤ → ℂ) k := by
  classical
  have hc := fourierCoeff.const_mul (fourier (T := 2 * Real.pi) 0) c k
  rw [fourierCoeff_fourier] at hc
  simp only [fourier_zero, mul_one] at hc
  rw [hc]
  by_cases hk : k = 0 <;> simp [Pi.single, hk]

theorem prescribedContinuousFourierDerivative : PrescribedContinuousFourierDerivative := by
  classical
  intro W V hW hV hDiff t
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let V₁ (s : ℝ) := V (s : PrescribedPeriodCircle)
  have hV₁ : Continuous V₁ := hV.comp (AddCircle.continuous_mk' T)
  have hPeriodic : Function.Periodic V₁ T := by
    intro s
    change V ((s + T : ℝ) : AddCircle T) = V (s : AddCircle T)
    rw [AddCircle.coe_add_period]
  have hMean : (∫ s in (0 : ℝ)..T, V₁ s) = 0 := by
    have h := hDiff 0
    have hEq : (1 / T) • (∫ s in (0 : ℝ)..T, V₁ s) = (0 : ℂ) := by
      simpa [fourierCoeff_eq_intervalIntegral V 0 0, V₁, T, fourier_zero] using h
    exact (smul_eq_zero.mp hEq).resolve_left (one_div_ne_zero hT.ne')
  let U (s : ℝ) := ∫ x in (0 : ℝ)..s, V₁ x
  have hUderiv (s : ℝ) : HasDerivAt U (V₁ s) s :=
    intervalIntegral.integral_hasDerivAt_right (hV₁.intervalIntegrable _ _)
      hV₁.stronglyMeasurable.stronglyMeasurableAtFilter hV₁.continuousAt
  have hUcont : Continuous U := continuous_iff_continuousAt.mpr fun s ↦ (hUderiv s).continuousAt
  have hUper : Function.Periodic U T := by
    intro s
    have hs := hPeriodic.intervalIntegral_add_eq_add 0 s (fun x y ↦ hV₁.intervalIntegrable x y)
    simpa only [U, zero_add, hMean, add_zero] using hs
  let U₀ : PrescribedPeriodCircle → ℂ := hUper.lift
  have hU₀ : Continuous U₀ := hUcont.quotient_lift _
  have coeffOn (F : PrescribedPeriodCircle → ℂ) (k : ℤ) :
      fourierCoeffOn hT (fun s : ℝ ↦ F (s : PrescribedPeriodCircle)) k =
        fourierCoeff F k := by
    rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral F k 0]
    have hterm (s : ℝ) :
        fourier (-k) (s : AddCircle (T - 0)) = fourier (-k) (s : AddCircle T) :=
      congrArg (fun p : ℝ ↦ fourier (-k) (s : AddCircle p)) (sub_zero T)
    simp only [hterm, sub_zero, zero_add, T]
  have hMode (k : ℤ) (hk : k ≠ 0) : fourierCoeff U₀ k = fourierCoeff W k := by
    have h := fourierCoeffOn_of_hasDerivAt hT hk (fun s _ ↦ hUderiv s)
      (hV₁.intervalIntegrable 0 T)
    have hBoundary : U T = U 0 := by simpa only [zero_add] using hUper 0
    change fourierCoeffOn hT (fun s : ℝ ↦ U₀ (s : PrescribedPeriodCircle)) k =
      1 / (-2 * Real.pi * Complex.I * (k : ℂ)) *
        (fourier (-k) (0 : AddCircle (T - 0)) * (U T - U 0) -
          (T - 0) * fourierCoeffOn hT (fun s : ℝ ↦ V (s : PrescribedPeriodCircle)) k) at h
    rw [coeffOn, coeffOn, hBoundary, sub_self, mul_zero, zero_sub, sub_zero, hDiff] at h
    rw [h]
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    simp only [T, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp
  let c := fourierCoeff W 0 - fourierCoeff U₀ 0
  have hUintegrable : Integrable U₀ (@AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive) :=
    hU₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace U₀)
  have hSum := fourierCoeff.add (integrable_const c) hUintegrable
  have hEq : (fun θ ↦ c + U₀ θ) = W := by
    apply continuous_fourier_ext _ _ (continuous_const.add hU₀) hW
    intro k
    change fourierCoeff ((fun _ ↦ c) + U₀) k = fourierCoeff W k
    rw [hSum, Pi.add_apply, constant_coefficient]
    by_cases hk : k = 0
    · simp [hk, c]
    · simp [Pi.single_eq_of_ne hk, hMode k hk]
  have hLift : (fun s : ℝ ↦ W (s : PrescribedPeriodCircle)) = fun s ↦ c + U s := by
    funext s
    exact (congrFun hEq (s : PrescribedPeriodCircle)).symm
  rw [hLift]
  exact (hUderiv t).const_add c

end ForsytheCG

#print axioms ForsytheCG.prescribedContinuousFourierDerivative
