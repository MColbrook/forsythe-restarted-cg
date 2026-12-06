module

public import RestartedCG.ContourProjectorStatement

@[expose] public section


open Set Metric

namespace ForsytheCG

noncomputable def contourFunction {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℂ → E →L[ℂ] E) (c : ℂ) (r : ℝ) (f : ℂ → ℂ) : E →L[ℂ] E :=
  normalizedContourIntegral (fun z ↦ f z • R z) c r

/-- Passing from a holomorphic function to its divided difference reduces
its contour action by one power of the nilpotent part. -/
def ContourCalculusStep : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
    ∀ (A : E →L[ℂ] E) (R : ℂ → E →L[ℂ] E) (c a : ℂ) (r : ℝ) (f : ℂ → ℂ) (x : E),
      let F := contourFunction R c r
      let P := normalizedContourIntegral R c r
      let N := A-a • (1 : E →L[ℂ] E)
      0 ≤ r → AnalyticOnNhd ℂ f (closedBall c r) → ContinuousOn R (sphere c r) →
      (∀ z ∈ sphere c r, ∀ v, R z ((z • (1 : E →L[ℂ] E)-A) v) = v) →
      F f x = f a • P x + F (dslope f a) (N x)

end ForsytheCG
