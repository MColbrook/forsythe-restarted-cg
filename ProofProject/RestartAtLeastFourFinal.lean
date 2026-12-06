module

public import ProofProject.TwoRestartRealizedRestartFourBase
public import ProofProject.TwoRestartRealizedCurrentRemainderExtension
public import ProofProject.TwoRestartRealizedOneStepPersistence
public import ProofProject.TwoRestartRealizedSelectedExactShadow

@[expose] public section


/-!
# Forsythe counterexamples for every restart length at least four

This is the unconditional endpoint of the construction. The realized restart-four seed, exact-return persistence, and
selected exact shadow are all supplied by kernel-checked constructions.
-/

namespace ProofProject

noncomputable section

/-- The construction retains diagonality, as required by the negative half
of the specified sharp-classification theorem. -/
theorem diagonalCounterexamples_restartLengthAtLeastFour_proved :
    ∀ s : ℕ, 4 ≤ s → HasDiagonalForsytheCounterexample s := by
  let hfour : TwoRestartRealizedRegularHopfConfiguration 4 :=
    Classical.choice
      nonempty_twoRestartRealizedRegularHopfConfiguration_four
  let hshadow :
      TwoRestartRealizedRegularSelectedPostHopfExactWeightShadowTheorem :=
    twoRestartRealizedRegularSelectedPostHopfExactWeightShadow
      (fun _r _hr configuration ↦
        configuration.hasUniformLocalCompatibility_unconditional)
  exact hasDiagonalForsytheCounterexample_all_ge_four_of_twoRestartRealizedChain
    hfour
    twoRestartRealizedRegularHopfOneStepPersistence_proved
    hshadow

/-- The separately configured statement forgets only diagonality. -/
theorem counterexamples_restartLengthAtLeastFour_proved :
    ∀ s : ℕ, 4 ≤ s → HasForsytheCounterexample s :=
  counterexamples_restartLengthAtLeastFour_of_diagonal
    diagonalCounterexamples_restartLengthAtLeastFour_proved

end

end ProofProject
