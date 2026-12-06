module

public import RestartedCG.FiniteContourCalculusStatement

@[expose] public section


open Set Metric NormedSpace

namespace ForsytheCG

/-- The finite contour calculus carries the scalar exponential
to the operator exponential, via the uniformly convergent series. -/
def ContourCalculusExponential : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E],
  ∀ (ι : Type) [Fintype ι] (A : E →L[ℂ] E) (R : ℂ → E →L[ℂ] E) (c : ι → ℂ) (r : ι → ℝ),
    let F := fun f : ℂ → ℂ ↦ ∑ i, contourFunction R (c i) (r i) f
    (∀ i, 0 < r i) →
    (∀ i j, i ≠ j → Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) →
    (∀ i, ContinuousOn R (sphere (c i) (r i))) →
    (∀ z, (∀ i, z ∉ ball (c i) (r i)) → ∀ x, R z ((z • (1 : E →L[ℂ] E)-A) x) = x) →
    ∀ f : ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ f (closedBall (c i) (r i))) →
      F (Complex.exp ∘ f) = exp (F f)

end ForsytheCG
