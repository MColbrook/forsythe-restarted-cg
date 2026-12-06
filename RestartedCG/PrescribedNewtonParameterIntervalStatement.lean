module

public import RestartedCG.QuarticExampleDataStatement

@[expose] public section


open ProofProject Set

namespace ForsytheCG

/-- The entire prescribed Newton parameter interval lies strictly inside
the isolated algebraic branch. -/
def PrescribedNewtonParameterInterval : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    let r := supplementDyadic (-350000000)
    Icc (d.qStar-r) (d.qStar+r) ⊆ interior restartFourQInterval

end ForsytheCG
