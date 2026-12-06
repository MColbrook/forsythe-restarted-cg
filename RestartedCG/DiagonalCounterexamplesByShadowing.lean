module

public import RestartedCG.DiagonalCounterexamplesByShadowingStatement
public import RestartedCG.HopfDegreeConfiguration
public import RestartedCG.LogarithmicWeightShadow

@[expose] public section


namespace RestartedCG

theorem diagonalCounterexamplesByShadowing : diagonalCounterexamplesByShadowingStatement := by
  intro s hs
  obtain ⟨configuration⟩ := hopfDegreeConfiguration s hs
  obtain ⟨_, _, _, hcg, _⟩ := logarithmicWeightShadow s configuration
  exact hcg

end RestartedCG

#print axioms RestartedCG.diagonalCounterexamplesByShadowing
