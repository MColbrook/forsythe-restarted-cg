module

public import RestartedCG.PrescribedStateComplexificationStatement

@[expose] public section


namespace ForsytheCG

/-- Complexification of the real variational matrix is real-linear in
that matrix, with the stated Euclidean norm loss. -/
def PrescribedComplexificationOperator : Prop :=
  let E := Fin 7 → ℝ
  let C := PeriodicComplexVector 7
  ∃ H : (E →L[ℝ] E) →L[ℝ] (C →L[ℂ] C),
    (∀ A, H A = prescribedEuclideanComplexification A) ∧ ‖H‖ ≤ 3

end ForsytheCG
