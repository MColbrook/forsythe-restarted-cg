module

public import ProofProject.RestartFourCriticalAlphaQQProduct11
public import ProofProject.RestartFourCriticalAlphaQNumeratorSplitTactics

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQVC11_raw :
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorVCFixedAlphaQDerivArithmetic x1 ∈
      Icc (5 / 100000 : ℝ) (6 / 100000 : ℝ) := by
  restart_four_qpartial_numerator_vc_certificate

end

end ProofProject
