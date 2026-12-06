module

public import RestartedCG.QuarticExampleWeightedSpectralBasisStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- The actual certified scalar Jacobians have a differentiable complex
eigenbranch, with the visible coordinate normalized at the crossing. -/
def PrescribedScalarEigenbranch : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    ∃ (sigma omega : ℝ → ℝ) (V : ℝ → PrescribedComplexState)
      (ds dw : ℝ) (dV : PrescribedComplexState),
      sigma 0 = 0 ∧ omega 0 = d.omegaStar ∧
      HasDerivAt sigma ds 0 ∧ HasDerivAt omega dw 0 ∧ HasDerivAt V dV 0 ∧
      ds = prescribedFourierCrossingSpeed d ∧ WithLp.ofLp (V 0) 0 = 1 ∧
      (∀ᶠ μ in 𝓝 (0 : ℝ),
        prescribedScalarJacobian d (d.qStar + μ) (V μ) =
          ((sigma μ : ℂ) + (omega μ : ℂ) * Complex.I) • V μ)

end ForsytheCG
