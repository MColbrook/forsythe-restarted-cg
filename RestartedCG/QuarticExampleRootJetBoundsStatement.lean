module

public import RestartedCG.QuarticExampleRootJetRelationsStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- All four higher derivative bounds of (S.4.10) for the selected minus and plus root branches
over the full closed parameter interval. -/
def PrescribedRootHigherDerivativeBounds : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ i : Fin 8,
    ∀ x, (x = (fun t ↦ restartFourMinusRootBranch t i) ∨
      x = (fun t ↦ restartFourPlusRootBranch t i)) →
      |rootJet x 2 q| < supplementDyadic 175 ∧ |rootJet x 3 q| < supplementDyadic 294 ∧
      |rootJet x 4 q| < supplementDyadic 420 ∧ |rootJet x 5 q| < supplementDyadic 550

end ForsytheCG