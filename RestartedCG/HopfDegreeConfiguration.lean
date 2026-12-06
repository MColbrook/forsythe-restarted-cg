module

public import RestartedCG.HopfDegreeConfigurationStatement
public import ProofProject.TwoRestartRealizedRestartFourBase
public import ProofProject.TwoRestartRealizedOneStepPersistence

@[expose] public section


namespace RestartedCG

open ProofProject

/-- One-step degree elevation gives Hopf configurations at every restart length at least four and
preserves the quadratic coefficients of the return. -/
theorem hopfDegreeConfiguration : hopfDegreeConfigurationStatement := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact nonempty_twoRestartRealizedRegularHopfConfiguration_four
  | succ s hs ih =>
      rcases ih with ⟨configuration⟩
      rcases twoRestartRealizedRegularHopfOneStepPersistence_proved s hs configuration with ⟨step⟩
      exact ⟨step.target⟩

end RestartedCG

#print axioms RestartedCG.hopfDegreeConfiguration
