module

public import RestartedCG.GeneralizedResolventStatement

@[expose] public section


open Metric
open scoped Classical

namespace ForsytheCG

/-- The normalized contour integral of an operator-valued function. -/
noncomputable def normalizedContourIntegral {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (R : ℂ → E) (c : ℂ) (r : ℝ) : E :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • circleIntegral R c r

/-- The Riesz integral is exactly the identity on generalized
eigenvectors inside the contour and zero on those outside. -/
def ContourProjector : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
    ∀ (A : E →L[ℂ] E) (R : ℂ → E →L[ℂ] E) (c eig : ℂ) (r : ℝ) (x : E) (m : ℕ),
      let N := A - eig • (1 : E →L[ℂ] E)
      0 < r → eig ∉ sphere c r → (N^m) x = 0 →
      ContinuousOn R (sphere c r) →
      (∀ z ∈ sphere c r, ∀ v, R z ((z • (1 : E →L[ℂ] E) - A) v) = v) →
      (normalizedContourIntegral R c r) x = if eig ∈ ball c r then x else 0

end ForsytheCG
