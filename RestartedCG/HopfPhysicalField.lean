module

public import RestartedCG.HopfPhysicalFieldStatement
public import ProofProject.SpectralNormalizedCriticalMap

@[expose] public section


namespace RestartedCG

open ProofProject

theorem hopfPhysicalField : hopfPhysicalFieldStatement := by
  intro s source q z
  simp only [spectralLeadingJoint, scalarHopfLeadingField, scalarHopfStateA_stateJoin,
    scalarHopfStateU_stateJoin, scalarHopfStateB_stateJoin, scalarHopfStatePhi_stateJoin,
    hopfPeriodicMass, mul_comm, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

end RestartedCG

#print axioms RestartedCG.hopfPhysicalField
