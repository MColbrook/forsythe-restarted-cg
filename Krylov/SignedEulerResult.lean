module
public import Krylov.SignedEulerContract
public import Krylov.SignedEulerParameters

@[expose] public section
namespace ForsytheKrylov.SignedEuler

theorem parametricExpansion : SignedEulerContract.ParametricExpansion :=
  RestartedCG.signedSourceWeightedExpansion

end ForsytheKrylov.SignedEuler