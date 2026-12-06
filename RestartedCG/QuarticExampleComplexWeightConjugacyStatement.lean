module

public import RestartedCG.QuarticExampleWeightedSpectralBasisStatement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section


namespace ForsytheCG

/-- Complexification preserves the exact seven-dimensional weight
Jacobian similarity and the unchanged first coordinate in (S.5.1). -/
def PrescribedComplexWeightConjugacy : Prop :=
  ∀ (A W L : Matrix (Fin 7) (Fin 7) ℝ),
    IsUnit L.det → W * L = L * A → (∀ x, (L.mulVec x) 0 = x 0) →
    ∃ U : PrescribedComplexState ≃L[ℂ] PrescribedComplexState,
      (∀ x, U x = Matrix.toEuclideanLin (L.map Complex.ofRealHom) x) ∧
      (∀ x, Matrix.toEuclideanLin (W.map Complex.ofRealHom) (U x) =
        U (Matrix.toEuclideanLin (A.map Complex.ofRealHom) x)) ∧
      (∀ x, WithLp.ofLp (U x) 0 = WithLp.ofLp x 0)

end ForsytheCG
