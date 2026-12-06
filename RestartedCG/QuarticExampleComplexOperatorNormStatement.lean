module

public import RestartedCG.QuarticExampleComplexWeightConjugacyStatement

@[expose] public section


namespace ForsytheCG

/-- The Euclidean operator norms of the real and complex
representations of the actual weight matrix agree. -/
def PrescribedComplexOperatorNorm : Prop :=
  ∀ M : Matrix (Fin 7) (Fin 7) ℝ,
    ‖Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℂ) (M.map Complex.ofRealHom)‖ =
      ‖Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℝ) M‖

end ForsytheCG
