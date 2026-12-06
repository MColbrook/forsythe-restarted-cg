module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


open scoped ContDiff

namespace ForsytheCG

/-- The first two derivatives along a quadratic time path. The convention
uses `p(t)=b+t v+t² e`, so its second derivative is `2 e`. -/
def PrescribedQuadraticPathJet : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X → Y) (b v e : X),
    ContDiffAt ℝ 2 F b →
    let p (t : ℝ) := b + t • v + t ^ 2 • e
    deriv (F ∘ p) 0 = fderiv ℝ F b v ∧
    iteratedDeriv 2 (F ∘ p) 0 =
      fderiv ℝ (fderiv ℝ F) b v v + (2 : ℝ) • fderiv ℝ F b e

end ForsytheCG
