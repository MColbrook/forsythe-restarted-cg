module

public import Mathlib

@[expose] public section


open scoped NNReal

namespace ForsytheCG

/-- The choice of a common block length and of local inverse branches, from compactness and the
cube-zero return derivative. -/
def UnipotentBlockBranches : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E],
    ∀ (G : E → E) (N : E → E →L[ℝ] E) (K : Set E) (C : NNReal) (θ : ℝ),
      IsCompact K → 0 ≤ θ → θ < 1 →
      (∀ p ∈ K, G p = p ∧ HasStrictFDerivAt G (1 + N p) p ∧
        (N p) ^ 3 = 0 ∧ ‖N p‖₊ ≤ C) →
      ∃ l : ℕ, 1 ≤ l ∧
        let M : NNReal := 1 + l * C + ((l : NNReal) * (l + 1) / 2) * C ^ 2
        (2 * (M : ℝ)) * θ ^ l < 1 ∧
          ∃ (U : Set E) (r : ℝ), IsOpen U ∧ K ⊆ U ∧ 0 < r ∧
            ∀ x ∈ U, ∃ inv : E → E, inv (G^[l] x) = x ∧
              (∀ y ∈ Metric.closedBall (G^[l] x) r, G^[l] (inv y) = y) ∧
              LipschitzOnWith (2 * M) inv (Metric.closedBall (G^[l] x) r)

end ForsytheCG
