module

public import RestartedCG.QuarticExampleRootDerivativeStatement

@[expose] public section


namespace ForsytheCG

open Polynomial ProofProject

/-- The first derivative formula (S.4.9) and its exact bound (S.4.10),
at every parameter in the closed Hopf interval. -/
def PrescribedRootFirstDerivative : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ i : Fin 8,
    let xm := fun s ↦ restartFourMinusRootBranch s i
    let xp := fun s ↦ restartFourPlusRootBranch s i
    deriv xm q = restartFourR.eval (xm q) / (restartFourFminus q).derivative.eval (xm q) ∧
    deriv xp q = restartFourR.eval (xp q) / (restartFourFplus q).derivative.eval (xp q) ∧
    |deriv xm q| < supplementDyadic 58 ∧
    |deriv xp q| < supplementDyadic 58

end ForsytheCG