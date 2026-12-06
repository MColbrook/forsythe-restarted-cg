module

public import RestartedCG.QuarticExampleAugmentedFourierStatement

@[expose] public section


namespace ForsytheCG

/-- The common centre projector and phase evaluator determine the
normalized right eigenvector and its left linear functional. -/
def PrescribedNormalizedCentrePairUnique : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c₁ c₂ : PrescribedAugmentedFourierData E),
    c₁.P 2 = c₂.P 2 → (∀ x, c₁.a x = c₂.a x) →
    c₁.v = c₂.v ∧ c₁.ell = c₂.ell

end ForsytheCG
