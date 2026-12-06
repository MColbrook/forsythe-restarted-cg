module

public import Mathlib

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- The accumulated Lipschitz factor for a finite number of error terms. -/
def blockErrorGrowth (L : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, L ^ j

/-- Propagate the starting error and the per-step geometric defects
through a finite stretch of the comparison sequence. -/
def FiniteStepErrorPropagation.{u} : Prop :=
  ∀ (E : Type u) [MetricSpace E] (G : E → E) (x : ℕ → E) (y : E)
    (n l : ℕ) (L C θ : ℝ), 0 ≤ L → 0 ≤ C → 0 ≤ θ → θ ≤ 1 →
    (∀ k < l, dist (G ((G^[k]) y)) (G (x (n + k))) ≤
      L * dist ((G^[k]) y) (x (n + k))) →
    (∀ k < l, dist (G (x (n + k))) (x (n + k + 1)) ≤ C * θ ^ (n + k)) →
    ∀ k ≤ l, dist ((G^[k]) y) (x (n + k)) ≤
      L ^ k * dist y (x n) + C * θ ^ n * blockErrorGrowth L k

/-- Control the block defect by the one-step defects. The Lipschitz bound
is needed only for the comparisons within each block. -/
def FiniteBlockDefectFromStepDefect.{u} : Prop :=
  ∀ (E : Type u) [MetricSpace E] (G : E → E) (x : ℕ → E)
    (l : ℕ) (L C θ : ℝ), 0 ≤ L → 0 ≤ C → 0 ≤ θ → θ ≤ 1 →
    (∀ n k, k < l → dist (G ((G^[k]) (x n))) (G (x (n + k))) ≤
      L * dist ((G^[k]) (x n)) (x (n + k))) →
    (∀ n, dist (G (x n)) (x (n + 1)) ≤ C * θ ^ n) →
    ∀ n, dist ((G^[l]) (x n)) (x (n + l)) ≤
      (C * blockErrorGrowth L l) * θ ^ n

/-- An exact orbit that tracks a comparison sequence at block indices
tracks it at every index when the intervening one-step defects are geometric. -/
def GeometricTrackingBetweenBlocks.{u} : Prop :=
  ∀ (E : Type u) [MetricSpace E] (G : E → E) (x : ℕ → E) (y : E)
    (l : ℕ) (L C A θ : ℝ), 0 < l → 0 ≤ L → 0 ≤ C → 0 ≤ A → 0 < θ → θ ≤ 1 →
    (∀ n, dist (G ((G^[n]) y)) (G (x n)) ≤ L * dist ((G^[n]) y) (x n)) →
    (∀ n, dist (G (x n)) (x (n + 1)) ≤ C * θ ^ n) →
    (∀ j, dist (((G^[l])^[j]) y) (x (j * l)) ≤ A * (θ ^ l) ^ j) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, dist ((G^[n]) y) (x n) ≤ B * θ ^ n

end ForsytheCG
