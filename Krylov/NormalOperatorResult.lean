module

public import Krylov.NormalOperatorContract
public import Krylov.NormalSpectral

@[expose] public section
noncomputable section
namespace ForsytheKrylov.NormalSpectral

theorem operatorPhases : NormalOperatorContract.OperatorPhases := by
  intro E _ _ _ _ A hA hunit s hs r p hr hc
  exact normal_operator_law A hA hunit s hs r p hr hc

end ForsytheKrylov.NormalSpectral
