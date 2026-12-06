module

public import RestartedCG.ContourProjectorStatement

@[expose] public section


open Metric Set

namespace ForsytheCG

/-- Disjoint circles containing the spectrum give complementary
commuting projections by the normalized resolvent integrals. -/
def FiniteContourSplit : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E],
    ∀ (ι : Type) [Fintype ι], ∀ (A : E →L[ℂ] E) (R : ℂ → E →L[ℂ] E) (c : ι → ℂ) (r : ι → ℝ),
      let P := fun i ↦ normalizedContourIntegral R (c i) (r i)
      (∀ i, 0 < r i) →
      (∀ i j, i ≠ j → Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) →
      (∀ i, ContinuousOn R (sphere (c i) (r i))) →
      (∀ z, (∀ i, z ∉ ball (c i) (r i)) → ∀ x, R z ((z • (1 : E →L[ℂ] E) - A) x) = x) →
      (∑ i, P i) = 1 ∧
      (∀ i, P i * P i = P i ∧ Commute A (P i)) ∧
      (∀ i j, i ≠ j → P i * P j = 0)

end ForsytheCG
