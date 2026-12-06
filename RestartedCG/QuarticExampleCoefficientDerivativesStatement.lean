module

public import RestartedCG.QuarticExampleDeterminantDerivativesStatement
public import RestartedCG.QuarticExampleRawDeterminantStatement

@[expose] public section


open scoped BigOperators ContDiff

namespace ForsytheCG

open ProofProject

/-- The actual lower residual coefficients, by the adjugate formula in
the sign convention of (S.2.3). -/
noncomputable def prescribedJointCoefficient (i : Fin 4) (z : ℝ × (Fin 8 → ℝ)) : ℝ :=
  (1 / (prescribedJointGram z).det) *
    ∑ j : Fin 4, (prescribedJointGram z).adjugate i j * (-prescribedJointMoment j.val z)

/-- Joint coefficient derivative bounds through order five, including the
exact signed chart domain and verified determinant denominator. -/
def PrescribedJointCoefficientDerivativeBounds : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ w : Fin 8 → ℝ, ‖w‖ ≤ 2 →
    supplementDyadic (-209) < |(prescribedJointGram (q, w)).det| →
    ∀ i : Fin 4, ∀ k ≤ 5,
      ‖iteratedFDeriv ℝ k (prescribedJointCoefficient i) (q, w)‖ <
        supplementDyadic 19000

end ForsytheCG