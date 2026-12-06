module

public import RestartedCG.QuarticExampleFourierStatement
public import ProofProject.HopfSpectralRootBranch

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- Differentiating the weighted eigenpair and applying its normalized
left eigenvector gives the crossing column in (S.6.8). The scalar germ
comes from the unchanged characteristic factor on the S.5 branch. -/
def PrescribedCrossingProjection : Prop :=
  ∀ (d : RestartFourAlgebraicData)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E],
    ∀ (J : ℝ → E →L[ℝ] E) (V : ℝ → E) (sigma omega : ℝ → ℝ)
      (ell : E →L[ℂ] ℂ) (J' : E →L[ℝ] E) (V' : E) (ds dw : ℝ),
    let t := fun μ ↦ (sigma μ : ℂ) + (omega μ : ℂ) * Complex.I
    sigma 0 = 0 → omega 0 = d.omegaStar →
    HasDerivAt J J' 0 → HasDerivAt V V' 0 →
    HasDerivAt sigma ds 0 → HasDerivAt omega dw 0 →
    (∀ᶠ μ in 𝓝 0, J μ (V μ) = t μ • V μ) →
    (∀ x, ell (J 0 x) = t 0 * ell x) → ell (V 0) = 1 →
    ((fun μ ↦ restartFourHopfFunctional d (d.qStar + μ)) =ᶠ[𝓝 0]
      hopfSpectralCrossingExpression sigma omega) →
    ell (J' (V 0)) = (ds : ℂ) + (dw : ℂ) * Complex.I ∧
      (ell (J' (V 0))).re = prescribedFourierCrossingSpeed d

end ForsytheCG
