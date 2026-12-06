module

public import ProofProject.RestartFourCriticalAlphaQNumerator00

@[expose] public section


/-! # Fixed-alpha q derivative of the restart-four (1,0) endpoint numerator -/

namespace ProofProject

noncomputable section

open Set

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem restartFourCriticalAlphaQNumerator10_raw :
    ∀ q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc
      (2952193 / 10000000 : ℝ)
      (29521955 / 100000000 : ℝ),
    ∀ h0 ∈ Icc
      (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc
      (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc
      (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNumeratorPlusFixedAlphaQDerivArithmetic
        q a h0 h1 x1 0 ∈ Icc (-4985 / 100 : ℝ) (-4981 / 100 : ℝ) := by
  restart_four_qpartial_numerator_cell_certificate

end


end ProofProject
