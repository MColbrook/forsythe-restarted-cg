module

public import RestartedCG.HopfDegreeCrossingStatement
public import RestartedCG.HopfDegreeSpectrum
public import ProofProject.HopfSpectralRootBranch
public import ProofProject.SpectralHopfBaseFactorization
public import ProofProject.SpectralExpectedHopfSpectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section


namespace RestartedCG

open ProofProject Polynomial Filter
open scoped Topology

private theorem analyticAt_realSqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have hlog : AnalyticAt ℝ (fun t : ℝ ↦ Real.log t * (1 / 2 : ℝ)) x :=
    (analyticAt_log hx).mul analyticAt_const
  have hexp : AnalyticAt ℝ (fun t : ℝ ↦ Real.exp (Real.log t * (1 / 2 : ℝ))) x :=
    analyticAt_rexp.comp (f := fun t : ℝ ↦ Real.log t * (1 / 2 : ℝ)) hlog
  apply hexp.congr
  filter_upwards [Ioi_mem_nhds hx] with t ht
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]

set_option maxHeartbeats 1000000 in
theorem hopfDegreeCrossing : hopfDegreeCrossingStatement := by
  intro s source
  dsimp only
  let ω₀ := source.hopfFamily.linearData.frequency
  let τ := source.hopfCharacteristic.thetaTrace
  let K := source.hopfCharacteristic.thetaConstant
  let Δ := fun μ ↦ 4 * K μ - τ μ ^ 2
  let ρ := fun μ ↦ Real.sqrt (Δ μ)
  let H := fun μ ↦ scalarHopfFunctionalFromTheta (τ μ) (K μ)
  have hω₀ : 0 < ω₀ := source.hopfFamily.linearData.frequency_pos
  obtain ⟨hτ₀, hK₀⟩ : τ 0 = -2 * ω₀ ^ 2 ∧ K 0 = ω₀ ^ 2 * (1 + ω₀ ^ 2) :=
    source.hopfBase_reducedCoefficients
  have hΔ₀ : Δ 0 = (2 * ω₀) ^ 2 := by
    simp only [Δ, hτ₀, hK₀]
    ring
  have hΔpos : 0 < Δ 0 := by rw [hΔ₀]; positivity
  have hρ₀ : ρ 0 = 2 * ω₀ := by
    dsimp only [ρ]
    rw [hΔ₀, Real.sqrt_sq_eq_abs, abs_of_pos (by positivity : 0 < 2 * ω₀)]
  have hτ : AnalyticAt ℝ τ 0 := source.hopfCharacteristic.thetaTrace_analyticAt
  have hK : AnalyticAt ℝ K 0 := source.hopfCharacteristic.thetaConstant_analyticAt
  have hΔ : AnalyticAt ℝ Δ 0 := (analyticAt_const.mul hK).sub (hτ.pow 2)
  have hρ : AnalyticAt ℝ ρ 0 := (analyticAt_realSqrt hΔpos).comp (f := Δ) hΔ
  obtain ⟨σ, ω, hσ₀, hω, hσa, hωa, hspec⟩ := exists_analytic_hopfSpectralBranch τ ρ ω₀ hτ hρ hτ₀ hρ₀
  have hΔnear : ∀ᶠ μ in 𝓝 (0 : ℝ), 0 < Δ μ :=
    hΔ.continuousAt.tendsto.eventually (Ioi_mem_nhds hΔpos)
  have hrelations : ∀ᶠ μ in 𝓝 (0 : ℝ),
      σ μ ^ 2 - σ μ - ω μ ^ 2 = τ μ / 2 ∧
      ω μ * (2 * σ μ - 1) = -(ρ μ / 2) ∧ ρ μ ^ 2 = Δ μ := by
    filter_upwards [hspec, hΔnear] with μ hm hpos
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst hm), eq_neg_of_add_eq_zero_left (congrArg Prod.snd hm),
      Real.sq_sqrt hpos.le⟩
  have hformula : H =ᶠ[𝓝 (0 : ℝ)] hopfSpectralCrossingExpression σ ω := by
    filter_upwards [hrelations] with μ hm
    simp only [H, scalarHopfFunctionalFromTheta, scalarHopfThetaDiscriminant,
      hopfSpectralCrossingExpression, hm.1, hm.2.1]
    have hs := hm.2.2
    dsimp only [Δ] at hs
    nlinarith only [hs]
  have hrate : deriv σ 0 = -deriv H 0 / (1 + 4 * ω₀ ^ 2) :=
    realHopfSpectral_realPartDeriv_eq_crossingQuotient H σ ω ω₀ _ _ _
      source.hopfCharacteristic.functional_analyticAt.differentiableAt.hasDerivAt
      hσa.differentiableAt.hasDerivAt hωa.differentiableAt.hasDerivAt hσ₀ hω hformula
  have hrateNe : deriv σ 0 ≠ 0 := by
    rw [hrate]
    exact div_ne_zero (neg_ne_zero.mpr source.hopfCharacteristic.functional_deriv_ne_zero) (by positivity)
  have hchar := (hopfDegreeSpectrum s source).1
  have hq : Tendsto (fun μ : ℝ ↦ source.parameter + μ) (𝓝 0) (𝓝 source.parameter) := by
    simpa using (tendsto_const_nhds (x := source.parameter)).add
      (tendsto_id : Tendsto (fun μ : ℝ ↦ μ) (𝓝 0) (𝓝 0))
  refine ⟨σ, ω, hσ₀, hω, hσa, hωa, ?_, ?_, hrate, hrateNe⟩
  · filter_upwards [hq.eventually hchar, hrelations] with μ hpc hm
    have hpc' : hopfDegreeReducedChar source (source.parameter + μ) =
        scalarHopfExpectedCharpoly 3 (τ μ) (K μ) := by simpa [τ, K] using hpc
    let ζ : ℂ := (σ μ : ℂ) + (ω μ : ℂ) * Complex.I
    let θ : ℂ := ζ * (ζ - 1)
    have hre : θ.re = τ μ / 2 := by
      simp only [θ, ζ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
        Complex.one_re, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      nlinarith only [hm.1]
    have him : θ.im = -(ρ μ / 2) := by
      simp only [θ, ζ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
        Complex.one_re, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      nlinarith only [hm.2.1]
    have hc : θ ^ 2 - (τ μ : ℂ) * θ + (K μ : ℂ) = 0 := by
      have hs := hm.2.2
      dsimp only [Δ] at hs
      apply Complex.ext
      · simp [pow_two, Complex.mul_re, hre, him]
        nlinarith only [hs]
      · simp [pow_two, Complex.mul_im, hre, him]
        ring
    simp only [θ] at hc
    change ((hopfDegreeReducedChar source (source.parameter + μ)).map Complex.ofRealHom).IsRoot ζ
    simp [hpc', Polynomial.IsRoot, scalarHopfExpectedCharpoly, hc]
  · have hbase : hopfDegreeReducedChar source source.parameter = scalarHopfExpectedCharpoly 3 (τ 0) (K 0) := by
      simpa only [sub_self, τ, K] using hchar.self_of_nhds
    rw [hbase, hτ₀, hK₀]
    exact scalarHopfExpectedCharpoly_hopfRoot_derivative_ne_zero 3 hω₀

end RestartedCG

#print axioms RestartedCG.hopfDegreeCrossing
