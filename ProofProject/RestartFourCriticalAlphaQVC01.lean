module

public import ProofProject.RestartFourCriticalAlphaQQProduct01
public import ProofProject.RestartFourCriticalAlphaQNumeratorSplitTactics

@[expose] public section


namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQVC01_raw :
    ∀ x0 ∈ Icc
      (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNumeratorVCFixedAlphaQDerivArithmetic x0 ∈
      Icc (-8622 / 1000 : ℝ) (-8621 / 1000 : ℝ) := by
  restart_four_qpartial_numerator_vc_certificate

end

end ProofProject
