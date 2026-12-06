module

public import RestartedCG.PrescribedStateComplexificationStatement

@[expose] public section


namespace ForsytheCG

/-- Complexifying a real matrix preserves an upper bound for its
Euclidean operator norm. -/
def PrescribedEuclideanComplexificationNorm : Prop :=
  ∀ (A : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ)) (K : ℝ), 0 ≤ K →
    (∀ x : EuclideanSpace ℝ (Fin 7),
      ‖prescribedStateEquiv (A (prescribedStateEquiv.symm x))‖ ≤ K*‖x‖) →
    ‖prescribedEuclideanComplexification A‖ ≤ K

end ForsytheCG
