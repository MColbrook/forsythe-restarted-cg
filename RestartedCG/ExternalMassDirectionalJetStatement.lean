module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section


namespace RestartedCG

/-- Convert the coordinate derivatives of a differentiable external-mass
map to the derivative along an arbitrary two-mass insertion. -/
def ExternalMassDirectionalJet : Prop :=
  ∀ (F : (Fin 2 → ℝ) → ℝ) (d e : Fin 2 → ℝ),
    DifferentiableAt ℝ F 0 →
    (∀ j : Fin 2, HasDerivAt (fun t ↦ F (fun h ↦ if h = j then t else 0)) (d j) 0) →
    HasDerivAt (fun t ↦ F (fun h ↦ t * e h)) (∑ j, e j * d j) 0

end RestartedCG
