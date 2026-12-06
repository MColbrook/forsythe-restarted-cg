module

public import Mathlib

@[expose] public section


namespace RestartedCG

open scoped BigOperators

/-- Stable part of the discrete Green operator. -/
noncomputable def shadowingForward {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L P : E →L[ℝ] E) (f : ℕ → E) (j : ℕ) : E :=
  ∑ i ∈ Finset.range j, (L ^ (j - 1 - i)) (P (f i))

/-- The term at index `j+i` in the unstable part, with `U` the backward map. -/
noncomputable def shadowingBackwardTerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U Q : E →L[ℝ] E) (f : ℕ → E) (j i : ℕ) : E :=
  (U ^ (i + 1)) (Q (f (j + i)))

/-- A bounded right inverse under the weighted geometric estimates on the stable and unstable
summands. -/
def shadowingGreenStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ (L P Q U : E →L[ℝ] E) (f : ℕ → E) (ρ θ M : ℝ),
      0 < ρ → ρ < 1 → 0 ≤ θ → θ < 1 → 0 ≤ M →
      (∀ x, P x + Q x = x) → (∀ x, Q (Q x) = Q x) →
      (∀ x, L (U x) = Q x) → (∀ x, Q (U x) = U x) →
      (∀ j i : ℕ, i < j → ‖(L ^ (j - 1 - i)) (P (f i))‖ ≤ M * ρ ^ j * θ ^ (j - 1 - i)) →
      (∀ j i : ℕ, ‖shadowingBackwardTerm U Q f j i‖ ≤ M * ρ ^ j * θ ^ i) →
      let u := fun j ↦ shadowingForward L P f j - ∑' i, shadowingBackwardTerm U Q f j i
      (∀ j, Summable (shadowingBackwardTerm U Q f j)) ∧
      (∀ j, u (j + 1) - L (u j) = f j) ∧
      (∀ j, ‖u j‖ ≤ 2 * M / (1 - θ) * ρ ^ j)

end RestartedCG
