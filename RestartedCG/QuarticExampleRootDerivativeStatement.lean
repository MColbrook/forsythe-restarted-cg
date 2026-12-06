module

public import ProofProject.RestartFourRootBranchConstruction
public import RestartedCG.SupplementDyadicStatement

@[expose] public section


namespace ForsytheCG

open Polynomial ProofProject

/-- The uniform denominator bound used when solving the implicit root
equations for the root derivatives in (S.4.9). -/
def PrescribedRootDerivativeDenominator : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ i : Fin 8,
    supplementDyadic (-14) <
      |(restartFourFminus q).derivative.eval (restartFourMinusRootBranch q i)| ∧
    supplementDyadic (-14) <
      |(restartFourFplus q).derivative.eval (restartFourPlusRootBranch q i)|

end ForsytheCG