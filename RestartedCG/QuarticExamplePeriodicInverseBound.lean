module

public import RestartedCG.QuarticExamplePeriodicInverseBoundStatement
public import RestartedCG.QuarticExampleAugmentedFourierBounded
public import RestartedCG.QuarticExampleFourierOperatorBound

@[expose] public section


namespace ForsytheCG

theorem prescribedPeriodicInverseBound : PrescribedPeriodicInverseBound := by
  intro E _ _ c hv hJ
  refine ⟨100 * (1 + ‖c.v‖) * supplementDyadic 18100000 ^ 2 * (1 + ‖c.Jprime‖), ?_, ?_⟩
  · exact prescribedFourierOperatorBound _ _ (norm_nonneg _) (norm_nonneg _) hv hJ
  · intro y hy hsum
    exact prescribedBoundedAugmentedFourierInverse E c y hy hsum

end ForsytheCG

#print axioms ForsytheCG.prescribedPeriodicInverseBound
