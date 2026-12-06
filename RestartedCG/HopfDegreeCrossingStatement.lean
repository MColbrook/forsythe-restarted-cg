module

public import RestartedCG.HopfDegreeSpectrumStatement

@[expose] public section


namespace RestartedCG

open ProofProject Polynomial Filter
open scoped Topology

/-- An analytic root branch of the reduced characteristic through the
positive simple imaginary root, with the exact transverse derivative. The
parameter `μ` is measured from the selected crossing. -/
def hopfDegreeCrossingStatement : Prop :=
  ∀ (s : ℕ) (source : SpectralElevatableHopfConfiguration s),
    let ω₀ := source.hopfFamily.linearData.frequency
    let H := fun μ ↦ scalarHopfFunctionalFromTheta
      (source.hopfCharacteristic.thetaTrace μ) (source.hopfCharacteristic.thetaConstant μ)
    ∃ σ ω : ℝ → ℝ,
      σ 0 = 0 ∧ ω 0 = ω₀ ∧ AnalyticAt ℝ σ 0 ∧ AnalyticAt ℝ ω 0 ∧
      (∀ᶠ μ in 𝓝 0, ((hopfDegreeReducedChar source (source.parameter + μ)).map
        Complex.ofRealHom).IsRoot ((σ μ : ℂ) + (ω μ : ℂ) * Complex.I)) ∧
      Polynomial.eval ((ω₀ : ℂ) * Complex.I)
        (derivative ((hopfDegreeReducedChar source source.parameter).map Complex.ofRealHom)) ≠ 0 ∧
      deriv σ 0 = -deriv H 0 / (1 + 4 * ω₀ ^ 2) ∧ deriv σ 0 ≠ 0

end RestartedCG
