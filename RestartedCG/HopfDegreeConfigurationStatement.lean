module

public import ProofProject.TwoRestartConcretePhysicalReturn

@[expose] public section


namespace RestartedCG

/-- For each restart length at least four there is a configuration carrying
the analytic Hopf data and the coefficients of its exact return map. -/
def hopfDegreeConfigurationStatement : Prop :=
  ∀ s : ℕ, 4 ≤ s → Nonempty (ProofProject.TwoRestartRealizedRegularHopfConfiguration s)

end RestartedCG
