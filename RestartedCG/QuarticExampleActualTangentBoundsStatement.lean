module

public import RestartedCG.QuarticExampleActualScalarRateBoundsStatement
public import RestartedCG.QuarticExampleTangentReconstructionStatement

@[expose] public section


namespace ForsytheCG

open ProofProject Polynomial

/-- Uniform bounds for the actual tangent coefficients and their partial a-derivatives at the
prescribed critical branch. The returned equilibrium bound concerns the scalar-coordinate
vector B*, before applying the weight chart. -/
def PrescribedActualTangentBounds : Prop :=
  ∀ (hb : RestartFourCriticalAlphaBounds),
    let d := restartFourBranchSelectedData hb
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval,
      (∀ g : Fin 2, ∀ j : Fin 3,
        |d.tangent q (d.alpha q) g j| ≤ (2 : ℝ) ^ 43 ∧
        |deriv (fun a ↦ d.tangent q a g j) (d.alpha q)| ≤ (2 : ℝ) ^ 43) ∧
      (∀ j : Fin 3,
        |-(∑ g : Fin 2, d.amplitude q g * d.tangent q (d.alpha q) g j)| ≤ (2 : ℝ) ^ 44) ∧
      (∀ j : Fin 3,
        |∑ g : Fin 2, d.amplitude q g *
            deriv (fun a ↦ d.tangent q a g j) (d.alpha q)| ≤ (2 : ℝ) ^ 44)

end ForsytheCG
