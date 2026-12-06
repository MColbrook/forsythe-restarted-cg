module

public import RestartedCG.QuarticExampleCoefficientDerivativesStatement

@[expose] public section


namespace ForsytheCG

/-- The adjugate expression for the differentiated coefficient map solves the
exact four signed CG moment equations in (S.2.3). -/
def PrescribedJointCoefficientFormula : Prop :=
  ∀ (q : ℝ) (w : Fin 8 → ℝ),
    (prescribedJointGram (q, w)).det ≠ 0 →
    (prescribedRawGram (fun i ↦ prescribedParametricNode i q) w).mulVec
        (fun j ↦ prescribedJointCoefficient j (q, w)) =
      -(prescribedRawMomentRhs (fun i ↦ prescribedParametricNode i q) w)

end ForsytheCG