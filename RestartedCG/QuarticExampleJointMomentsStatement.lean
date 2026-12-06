module

public import RestartedCG.QuarticExampleSpectralDerivativesStatement
public import RestartedCG.QuarticExampleWeightedDerivativeStatement

@[expose] public section


open scoped BigOperators ContDiff

namespace ForsytheCG

open ProofProject

/-- The actual moments underlying (S.2.3), with both the spectral
parameter and the independent signed weights allowed to vary. -/
noncomputable def prescribedJointMoment (r : ℕ) (z : ℝ × (Fin 8 → ℝ)) : ℝ :=
  ∑ i, z.2 i * (prescribedParametricNode i z.1) ^ r

/-- The uniform S.4 bound on all joint derivatives of the moments used
in the Gram matrix and right-hand side, through order five. The stronger
bound here leaves room for the derivatives of the inverse. -/
def PrescribedJointMomentDerivativeBounds : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ w : Fin 8 → ℝ, ‖w‖ ≤ 2 →
    ∀ r ≤ 7, ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (prescribedJointMoment r) (q, w)‖ <
      supplementDyadic 683

end ForsytheCG