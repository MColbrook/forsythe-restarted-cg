module

public import RestartedCG.PrescribedEuclideanFieldStatement
public import RestartedCG.PrescribedComplexVectorCoordinatesStatement
public import RestartedCG.FiniteMaxComplexificationStatement
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section


namespace ForsytheCG

noncomputable def prescribedComplexStateEquiv :
    (Fin 7 → ℂ) ≃L[ℂ] PeriodicComplexVector 7 :=
  (WithLp.linearEquiv 2 ℂ (Fin 7 → ℂ)).symm.toContinuousLinearEquiv

noncomputable def prescribedEuclideanComplexification
    (A : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ)) :
    PeriodicComplexVector 7 →L[ℂ] PeriodicComplexVector 7 :=
  Matrix.toEuclideanCLM (n := Fin 7) (𝕜 := ℂ)
    ((LinearMap.toMatrix' A.toLinearMap).map Complex.ofRealHom)

/-- The complex and real Euclidean Jacobians use the same basis matrix as
the real and complex maximum-norm variational operators. -/
def PrescribedStateComplexification : Prop :=
  ∀ (C : PrescribedComplexVectorCoordinates 7)
    (A : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ)),
    let e := prescribedStateEquiv
    let E := prescribedComplexStateEquiv
    let Ac := prescribedEuclideanComplexification A
    (∀ x, Ac (E x) = E (complexifyMaxMatrix 7 A x)) ∧
    (∀ v, C.ofReal (e (A (e.symm v))) = Ac (C.ofReal v)) ∧
    (∀ v, C.conj (Ac v) = Ac (C.conj v))

end ForsytheCG
