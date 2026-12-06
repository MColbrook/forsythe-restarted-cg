module

public import RestartedCG.QuarticExampleRawDerivativesStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open Polynomial

/-- The actual residual factors satisfy the exact four CG orthogonality
conditions, equivalently against every polynomial of degree below four. -/
def PrescribedJointResidualMoments : Prop :=
  ∀ (q : ℝ) (w : Fin 8 → ℝ),
    (prescribedJointGram (q, w)).det ≠ 0 →
    ∀ p : Polynomial ℝ, p.natDegree < 4 →
      ∑ i, w i * prescribedJointResidualFactor i (q, w) *
        p.eval (prescribedParametricNode i q) = 0

end ForsytheCG