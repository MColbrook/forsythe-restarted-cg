module

public import Mathlib

@[expose] public section


namespace RestartedCG

open scoped ENNReal NNReal

/-- Weighted sequences are represented by dividing coordinate j by ρ^j. -/
abbrev ShadowingSequence (E : Type) [NormedAddCommGroup E] :=
  lp (fun _ : ℕ ↦ E) ∞

/-- Recover the unscaled coordinate from the sequence in the sup norm. -/
noncomputable def shadowingCoordinate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : ℝ) (u : ShadowingSequence E) (j : ℕ) : E :=
  ρ ^ j • u j

/-- Defect of the time-varying block map relative to the linear recurrence. -/
def shadowingDefect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℕ → E → E) (L : E →L[ℝ] E) (p : E) (j : ℕ) (u : E) : E :=
  B j (p + u) - p - L u

/-- The weighted Banach fixed-point step for discrete shadowing, with the norm and right-inverse
estimates for K and the local defect estimates as inputs. -/
def shadowingFixedPointStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ (B : ℕ → E → E) (L : E →L[ℝ] E) (p : E) (ρ r δ : ℝ) (C η : ℝ≥0)
      (K : ShadowingSequence E →L[ℝ] ShadowingSequence E),
      0 < ρ → ρ < 1 → 0 ≤ r → 0 ≤ δ →
      ‖K‖ ≤ (C : ℝ) → C * η < 1 → (C : ℝ) * (δ + (η : ℝ) * r) ≤ r →
      (∀ f j, shadowingCoordinate ρ (K f) (j + 1) -
        L (shadowingCoordinate ρ (K f) j) = shadowingCoordinate ρ f j) →
      (∀ j, ‖shadowingDefect B L p j 0‖ ≤ δ * ρ ^ j) →
      (∀ j x y, ‖x‖ ≤ r * ρ ^ j → ‖y‖ ≤ r * ρ ^ j →
        ‖shadowingDefect B L p j x - shadowingDefect B L p j y‖ ≤ (η : ℝ) * ‖x - y‖) →
      ∃ z : ℕ → E, (∀ j, z (j + 1) = B j (z j)) ∧
        (∀ j, ‖z j - p‖ ≤ r * ρ ^ j)

end RestartedCG