module

public import RestartedCG.QuarticExampleScalarEigenbranchStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- Apply the differential of the two exponential mass coordinates.
The first five scalar components are already physical coordinates. -/
noncomputable def prescribedLogMassScale (c : Fin 2 → ℝ) (v : PrescribedComplexState) :
    PrescribedComplexState :=
  WithLp.toLp 2 (fun j : Fin 7 ↦
    if j = 5 then (c 0 : ℂ) * WithLp.ofLp v j
    else if j = 6 then (c 1 : ℂ) * WithLp.ofLp v j
    else WithLp.ofLp v j)

/-- Transport the actual scalar eigenbranch through the physical mass
differential and the differentiable weight chart along the branch. -/
def PrescribedWeightedEigenbranch : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    ∀ (L J : ℝ → PrescribedComplexState →L[ℝ] PrescribedComplexState),
    let D := fun μ ↦ prescribedLogMassScale (d.amplitude (d.qStar + μ))
    DifferentiableAt ℝ L 0 →
    (∀ x, WithLp.ofLp (L 0 x) 0 = WithLp.ofLp x 0) →
    (∀ᶠ μ in 𝓝 (0 : ℝ), ∀ t : ℂ, ∀ x, L μ (t • x) = t • L μ x) →
    (∀ᶠ μ in 𝓝 (0 : ℝ), ∀ x, J μ (L μ (D μ x)) =
      L μ (D μ (prescribedScalarJacobian d (d.qStar + μ) x))) →
    ∃ (sigma omega : ℝ → ℝ) (V : ℝ → PrescribedComplexState)
      (ds dw : ℝ) (dV : PrescribedComplexState),
      sigma 0 = 0 ∧ omega 0 = d.omegaStar ∧
      HasDerivAt sigma ds 0 ∧ HasDerivAt omega dw 0 ∧ HasDerivAt V dV 0 ∧
      ds = prescribedFourierCrossingSpeed d ∧ WithLp.ofLp (V 0) 0 = 1 ∧
      (∀ᶠ μ in 𝓝 (0 : ℝ), J μ (V μ) = ((sigma μ : ℂ) + (omega μ : ℂ) * Complex.I) • V μ)

end ForsytheCG
