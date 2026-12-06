module

public import RestartedCG.PrescribedEuclideanFieldStatement
public import RestartedCG.QuarticExampleLiteralNewtonStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- In the Euclidean periodic problem, differentiating the translated field uses the same real
matrix as the maximum-norm return. -/
def PrescribedEuclideanJacobianTransfer : Prop :=
  let E := Fin 7 → ℝ
  let Z := EuclideanSpace ℝ (Fin 7)
  let T := prescribedStateEquiv
  ∃ H : (E →L[ℝ] E) →L[ℝ] (Z →L[ℝ] Z),
    (∀ A x, H A x = T (A (T.symm x))) ∧
    ∀ (d : RestartFourAlgebraicData) (z : ℝ → E) (q μ : ℝ),
      let p := q+μ
      let G := fun q x ↦ prescribedEuclideanWeightField d (q,x)
      let m := fun x ↦ prescribedLeadingWeightField d (p,x)
      let J := fderiv ℝ m (z p)
      DifferentiableAt ℝ m (z p) →
      fderiv ℝ (prescribedTranslatedField G (T ∘ z) q μ) 0 = H J

end ForsytheCG
