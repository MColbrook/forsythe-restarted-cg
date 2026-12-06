module

public import ProofProject.SpectralLeadingCharacteristicBridge

@[expose] public section


namespace RestartedCG

open ProofProject Polynomial Filter
open scoped Topology

/-- The degree-six characteristic polynomial determined by the three-dimensional force matrix `𝓜`
at the equilibrium. -/
noncomputable def hopfDegreeReducedChar {s : ℕ} (source : SpectralElevatableHopfConfiguration s)
    (q : ℝ) : ℝ[X] :=
  (spectralLeadingThetaMatrix source q).charpoly.comp (X * (X - C 1))

/-- The full characteristic has precisely the extra neutral factors. The
retained analytic reduced coefficients give the six physical modes and the
transverse Hopf functional at the selected parameter in every degree. -/
def hopfDegreeSpectrumStatement : Prop :=
  ∀ (s : ℕ) (source : SpectralElevatableHopfConfiguration s),
    let τ := fun q ↦ source.hopfCharacteristic.thetaTrace (q - source.parameter)
    let K := fun q ↦ source.hopfCharacteristic.thetaConstant (q - source.parameter)
    let H := fun q ↦ τ q / 2 - (τ q ^ 2 - 4 * K q) / 4
    let ω := source.hopfFamily.linearData.frequency
    (∀ᶠ q in 𝓝 source.parameter,
      hopfDegreeReducedChar source q = scalarHopfExpectedCharpoly 3 (τ q) (K q)) ∧
    (0 < ω ∧ hopfDegreeReducedChar source source.parameter =
        (X + C 1) * (X - C 2) * ((X ^ 2 + C (ω ^ 2)) * ((X - C 1) ^ 2 + C (ω ^ 2)))) ∧
    AnalyticAt ℝ τ source.parameter ∧ AnalyticAt ℝ K source.parameter ∧
    τ source.parameter ^ 2 - 4 * K source.parameter < 0 ∧
    H source.parameter = 0 ∧ deriv H source.parameter ≠ 0

end RestartedCG
