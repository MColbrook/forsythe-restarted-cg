module

public import RestartedCG.QuarticExampleActualScalarHopfNormStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The bound for the normalized weighted Hopf eigenvector in (S.5.2), from the physical
differential and its scalar similarity. -/
def PrescribedActualWeightedHopfNorm : Prop :=
  ∀ (hb : RestartFourCriticalAlphaBounds),
    let d := restartFourBranchSelectedData hb
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ (T : PrescribedComplexState ≃L[ℂ] PrescribedComplexState)
      (L J : PrescribedComplexState →L[ℂ] PrescribedComplexState)
      (v : PrescribedComplexState),
    (∀ x, (T x).ofLp 0 = x.ofLp 0) →
    (∀ x, T x = L (prescribedLogMassScale (d.amplitude d.qStar) x)) →
    (∀ x, J (T x) = T (prescribedScalarJacobian d d.qStar x)) →
    ‖L‖ ≤ (2 : ℝ) ^ 5000 → v.ofLp 0 = 1 →
    J v = ((d.omegaStar : ℂ) * Complex.I) • v →
    ‖v‖ < (2 : ℝ) ^ 30000

end ForsytheCG
