module

public import RestartedCG.PrescribedStateComplexificationStatement
public import RestartedCG.QuarticExampleWeightedSpectralBasisStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- Real-to-complex extension preserves products and the distinguished coordinate. The scalar
derivative is computed from the certified matrix. -/
def PrescribedEuclideanComplexificationIdentities : Prop :=
  let E := Fin 7 → ℝ
  let C := PrescribedComplexState
  let Q := prescribedEuclideanComplexification
  let p : E →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  (∃ A : (E →L[ℝ] E) →ₐ[ℝ] (C →L[ℂ] C), ∀ L, A L = Q L) ∧
  (∀ L : E →L[ℝ] E, p.comp L = p → ∀ x : C, (Q L x).ofLp 0 = x.ofLp 0) ∧
  (∀ (d : RestartFourAlgebraicData) (q : ℝ) (x : C),
    Q ((restartFourScalarJacobian d q).toLin').toContinuousLinearMap x =
      prescribedScalarJacobian d q x) ∧
  (∀ L : E →L[ℝ] E, Function.Injective L → Function.Injective (Q L))

end ForsytheCG
