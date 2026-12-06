module

public import RestartedCG.QuarticExampleSpectralDerivativesStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The root functions in the signed return select the exact diagonal of (S.9.1). -/
def PrescribedParametricDiagonal : Prop :=
  ∀ q ∈ restartFourQInterval,
    let spectrum := fun i ↦ prescribedParametricNode i q
    (∀ i, spectrum i - 5 ∈ prescribedSelectedBox i ∧
      (prescribedSelectedPolynomial q i).eval (spectrum i - 5) = 0) ∧
    Function.Injective spectrum ∧ (∀ i, spectrum i ∈ Set.Ioo 1 10) ∧
    (Matrix.diagonal spectrum).PosDef

end ForsytheCG
