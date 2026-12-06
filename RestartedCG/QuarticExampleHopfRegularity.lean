module

public import RestartedCG.QuarticExampleHopfRegularityStatement
public import RestartedCG.QuarticExampleHopfOrbit
public import RestartedCG.QuarticExampleFourierDerivative
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


open MeasureTheory

namespace ForsytheCG

theorem prescribedFourierHopfRegularity : PrescribedFourierHopfRegularity := by
  intro Z _ _ n coordinates G z q Ω ε W V
  dsimp only
  intro hΩ hε hW hG hFourier hWeak
  let V₀ (θ : PrescribedPeriodCircle) := (Ω * ε)⁻¹ • G q (z + ε • W θ)
  have hνε : Ω * ε ≠ 0 := mul_ne_zero hΩ.ne' hε
  have hRhs : Continuous (fun θ ↦ G q (z + ε • W θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hInner : Continuous (fun x ↦ z + ε • W x) :=
      continuous_const.add (continuous_const.smul hW)
    exact ContinuousAt.comp' (f := fun x ↦ z + ε • W x) (g := G q)
      (hG θ) hInner.continuousAt
  have hV₀ : Continuous V₀ := continuous_const.smul hRhs
  have hAe : V =ᵐ[volume] V₀ := by
    filter_upwards [hWeak] with θ hθ
    rw [smul_smul] at hθ
    have h := congrArg (fun x : Z ↦ (Ω * ε)⁻¹ • x) hθ
    simpa only [V₀, smul_smul, inv_mul_cancel₀ hνε, one_smul] using h
  have hHaar : V =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive] V₀ := by
    have hPeriod : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hBad := ae_iff.mp hAe
    rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, smul_eq_mul] at hBad
    exact ae_iff.mpr ((mul_eq_zero.mp hBad).resolve_left hPeriod)
  have hDerivative (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ W (s : PrescribedPeriodCircle)) (V₀ (t : PrescribedPeriodCircle)) t := by
    have hCoordinate : HasDerivAt (fun s : ℝ ↦ coordinates (W (s : PrescribedPeriodCircle)))
        (coordinates (V₀ (t : PrescribedPeriodCircle))) t := by
      apply hasDerivAt_pi.mpr
      intro j
      let w : PrescribedPeriodCircle → ℂ := fun θ ↦ coordinates (W θ) j
      let v : PrescribedPeriodCircle → ℂ := fun θ ↦ coordinates (V₀ θ) j
      have hcw : Continuous w :=
        Complex.continuous_ofReal.comp ((continuous_apply j).comp (coordinates.continuous.comp hW))
      have hcv : Continuous v :=
        Complex.continuous_ofReal.comp ((continuous_apply j).comp (coordinates.continuous.comp hV₀))
      have hcoeff (k : ℤ) : fourierCoeff v k = (k : ℂ) * Complex.I * fourierCoeff w k := by
        have hA : (fun θ ↦ (coordinates (V θ) j : ℂ)) =ᵐ[
            @AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive] v := by
          filter_upwards [hHaar] with θ hθ
          simp [v, hθ]
        rw [← congrFun (fourierCoeff_congr_ae hA) k]
        exact hFourier j k
      have hd := prescribedContinuousFourierDerivative w v hcw hcv hcoeff t
      simpa only [Function.comp_def, w, v, Complex.reCLM_apply, Complex.ofReal_re]
        using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      using coordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hCoordinate
  apply prescribedClassicalHopfOrbit Z G z q Ω ε W V₀ hΩ hW hV₀ hG hDerivative
  exact Filter.Eventually.of_forall fun θ ↦ by
    rw [smul_smul]
    simp only [V₀, smul_smul, mul_inv_cancel₀ hνε, one_smul]

end ForsytheCG

#print axioms ForsytheCG.prescribedFourierHopfRegularity
