module

public import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
public import RestartedCG.SupplementDyadicStatement

@[expose] public section


namespace ForsytheCG

/-- Scalar reciprocal estimates for the signed Gram determinant. -/
def PrescribedReciprocalDerivativeBounds : Prop :=
  ∀ x : ℝ, supplementDyadic (-209) < |x| →
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (fun t : ℝ ↦ 1 / t) x‖ < supplementDyadic 1262

end ForsytheCG