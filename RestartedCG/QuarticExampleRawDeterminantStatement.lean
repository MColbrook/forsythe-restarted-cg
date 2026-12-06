module

public import RestartedCG.QuarticExampleGramPerturbationStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- A concrete determinant lower bound sufficient to clear denominators
when estimating the derivatives of the signed Gram inverse. -/
def PrescribedRawGramDeterminant : Prop :=
  ∀ (d : RestartFourAlgebraicData), IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (nodes : Fin 8 → ℝ),
    (∀ i, nodes i ∈ Set.Ioo 1 10) →
    (∀ i, nodes i - 5 ∈ prescribedSelectedBox i) →
    ∀ (a : ℝ) (ζ : Fin 4 → ℝ) (E : Fin 2 → ℝ),
    |a - d.alpha q| ≤ supplementDyadic (-24) →
    ‖ζ‖ + |E 0| + |E 1| ≤ supplementDyadic (-1000000) →
    supplementDyadic (-209) <
      |(prescribedRawGram nodes (prescribedRawWeights d q a ζ E)).det|

end ForsytheCG