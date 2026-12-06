module

public import ProofProject.RestartFourPhaseFullDifferential
public import RestartedCG.QuarticExampleAffineResidueStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

/-- The constant coordinate of the phase differential is the weighted
mean of the relative incoming polynomial variation, times C. -/
def PrescribedIncomingNormDifferential : Prop :=
  ∀ (d : RestartFourAlgebraicData) (q a : ℝ) (p pnext : ℝ[X]) (u c h₀ h₁ : ℝ),
    let ξ := restartFourCoreRoot d q
    let Δ := restartFourDelta d q
    let w := restartFourWeightP d q a
    Function.Injective ξ → (∀ i, Δ.eval (ξ i) = 0) →
    (∀ i, restartFourP.eval (ξ i) * (restartFourQ q).eval (ξ i) = restartFourC) →
    pnext.natDegree ≤ 3 →
    p * restartFourQ q + restartFourP * pnext =
      C c + C u * restartFourLPolynomial d q a +
        Δ * (C h₀ + C h₁ * X) →
    (∑ i, w i * (p.eval (ξ i) / restartFourP.eval (ξ i))) = c / restartFourC

end ForsytheCG
