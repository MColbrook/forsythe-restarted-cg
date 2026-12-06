module

public import RestartedCG.QuarticExampleLiteralScalingStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

/-- The full scaled box (S.4.6) maps into the unscaled weight box for either sign of the scale.
The bound on the scaled equilibrium is (S.4.2e). -/
def PrescribedScaledRawSource : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (a t : ℝ) (vStar V : Fin 4 → ℝ) (Ehat : Fin 2 → ℝ),
      |a - d.alpha q| ≤ supplementDyadic (-24) →
      ‖vStar‖ + |d.amplitude q 0| + |d.amplitude q 1| < supplementDyadic 500001 →
      ‖V - vStar‖ ≤ 1 →
      (∀ g, |Ehat g - d.amplitude q g| ≤ supplementDyadic (-20)) →
      |t| ≤ supplementDyadic (-2000000) →
      ‖(fun j ↦ t * V j)‖ + |t ^ 2 * Ehat 0| + |t ^ 2 * Ehat 1| ≤
        supplementDyadic (-1000000) ∧
      (0 < t →
        let w := prescribedRawWeights d q a (fun j ↦ t * V j) (fun g ↦ t ^ 2 * Ehat g)
        (∀ i, 0 < w i) ∧ ∑ i, w i = 1)

end ForsytheCG