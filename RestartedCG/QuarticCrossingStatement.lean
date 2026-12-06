module

public import RestartedCG.QuarticReducedStatement

@[expose] public section


namespace RestartedCG

open ProofProject Polynomial Filter

/-- A differentiable eigenvalue near the certified quartic Hopf point. The
parameter is shifted by \(q_*\), so the crossing is at zero. -/
def quarticReducedCrossingStatement : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    ∃ (sigma omega : ℝ → ℝ) (ds dw : ℝ), sigma 0 = 0 ∧ omega 0 = d.omegaStar ∧
      HasDerivAt sigma ds 0 ∧ HasDerivAt omega dw 0 ∧ (97 : ℝ) / 50 < |ds| ∧
      ∀ᶠ mu in nhds 0,
        (((quarticReducedLinearization d (d.qStar + mu)).map Complex.ofRealHom).charpoly).IsRoot
          ((sigma mu : ℂ) + (omega mu : ℂ) * Complex.I)

end RestartedCG
