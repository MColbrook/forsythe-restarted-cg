module

public import RestartedCG.ContourCalculusStepStatement

@[expose] public section


open Set Metric
open scoped Classical

namespace ForsytheCG

/-- The holomorphic calculus furnished by a finite set of Riesz
contours, with the identity function and all spectral restrictions. -/
def FiniteContourCalculus : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E],
  ∀ (ι : Type) [Fintype ι] (A : E →L[ℂ] E) (R : ℂ → E →L[ℂ] E) (c : ι → ℂ) (r : ι → ℝ),
    let P := fun i ↦ normalizedContourIntegral R (c i) (r i)
    let Fᵢ := fun i ↦ contourFunction R (c i) (r i)
    let F := fun f : ℂ → ℂ ↦ ∑ i, Fᵢ i f
    let H := fun f : ℂ → ℂ ↦ ∀ i, AnalyticOnNhd ℂ f (closedBall (c i) (r i))
    (∀ i, 0 < r i) →
    (∀ i j, i ≠ j → Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) →
    (∀ i, ContinuousOn R (sphere (c i) (r i))) →
    (∀ z, (∀ i, z ∉ ball (c i) (r i)) → ∀ x, R z ((z • (1 : E →L[ℂ] E)-A) x) = x) →
    F 1 = 1 ∧ F id = A ∧
    (∀ f g, H f → H g → F (f+g) = F f+F g) ∧
    (∀ (f : ℂ → ℂ) (b : ℂ), F (b • f) = b • F f) ∧
    (∀ f g, H f → H g → F (f*g) = F f*F g) ∧
    (∀ i f, H f → F f * P i = Fᵢ i f ∧ P i * F f = Fᵢ i f)

end ForsytheCG
