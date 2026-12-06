module

public import RestartedCG.QuarticExampleRawCoefficientFormulaStatement
public import RestartedCG.QuarticExampleRawUpdateStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- A degree-at-most-four polynomial with value one at zero and the
four exact CG moments is the chart residual polynomial. -/
def PrescribedJointResidualFromMoments : Prop :=
  ∀ (q : ℝ) (w : Fin 8 → ℝ) (p : Polynomial ℝ),
    (prescribedJointGram (q, w)).det ≠ 0 →
    p.natDegree ≤ 4 → p.eval 0 = 1 →
    (∀ j : Fin 4, ∑ i : Fin 8,
      w i * p.eval (prescribedParametricNode i q) * (prescribedParametricNode i q) ^ j.val = 0) →
    ∀ x : ℝ, prescribedRawFactor (fun j ↦ prescribedJointCoefficient j (q, w)) x = p.eval x

end ForsytheCG