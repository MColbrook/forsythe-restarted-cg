module

public import RestartedCG.PrescribedCanonicalRealFloquetStatement

@[expose] public section


namespace ForsytheCG

/-- The real principal-logarithm generator and stable Riesz projector
are determined by the prescribed monodromy and period. -/
def PrescribedCanonicalRealFloquetWitnessUnique : Prop :=
  ∀ (E Z : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z],
    letI := RestrictScalars.normedSpace ℝ ℂ Z
    ∀ (I : E →L[ℝ] Z) (Re : Z →L[ℝ] E) (M : Z →L[ℂ] Z)
      (T : ℝ) (B₁ S₁ B₂ S₂ : E →L[ℝ] E),
      3/2 < T → T < 2 →
      PrescribedCanonicalRealFloquetWitness E Z I Re M T B₁ S₁ →
      PrescribedCanonicalRealFloquetWitness E Z I Re M T B₂ S₂ →
      B₁ = B₂ ∧ S₁ = S₂

end ForsytheCG
