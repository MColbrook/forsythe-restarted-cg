module

public import RestartedCG.ShadowingFixedPointStatement

@[expose] public section


namespace RestartedCG

open scoped NNReal

/-- The split and power estimates give a bounded linear right inverse on the space of weighted
sequences. -/
def shadowingGreenOperatorStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ (L P Q U : E →L[ℝ] E) (ρ θ C : ℝ),
      0 < ρ → ρ < 1 → 0 ≤ θ → θ < 1 → 0 ≤ C →
      (∀ x, P x + Q x = x) → (∀ x, Q (Q x) = Q x) →
      (∀ x, L (U x) = Q x) → (∀ x, Q (U x) = U x) →
      (∀ (i : ℕ) x, ‖(L ^ i) (P x)‖ ≤ C * ρ * (ρ * θ) ^ i * ‖x‖) →
      (∀ (i : ℕ) x, ‖(U ^ (i + 1)) (Q x)‖ ≤ C * (θ / ρ) ^ i * ‖x‖) →
      ∃ K : ShadowingSequence E →L[ℝ] ShadowingSequence E,
        ‖K‖ ≤ 2 * C / (1 - θ) ∧
          ∀ f j, shadowingCoordinate ρ (K f) (j + 1) -
            L (shadowingCoordinate ρ (K f) j) = shadowingCoordinate ρ f j

/-- The weighted block orbit follows directly from the spectral splitting
and power bounds, together with the local defect estimates. -/
def shadowingBlockOrbitStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ (B : ℕ → E → E) (L P Q U : E →L[ℝ] E) (p : E)
      (ρ θ C r δ : ℝ) (M η : ℝ≥0),
      0 < ρ → ρ < 1 → 0 ≤ θ → θ < 1 → 0 ≤ C → 0 ≤ r → 0 ≤ δ →
      2 * C / (1 - θ) ≤ (M : ℝ) → M * η < 1 →
      (M : ℝ) * (δ + (η : ℝ) * r) ≤ r →
      (∀ x, P x + Q x = x) → (∀ x, Q (Q x) = Q x) →
      (∀ x, L (U x) = Q x) → (∀ x, Q (U x) = U x) →
      (∀ (i : ℕ) x, ‖(L ^ i) (P x)‖ ≤ C * ρ * (ρ * θ) ^ i * ‖x‖) →
      (∀ (i : ℕ) x, ‖(U ^ (i + 1)) (Q x)‖ ≤ C * (θ / ρ) ^ i * ‖x‖) →
      (∀ j, ‖shadowingDefect B L p j 0‖ ≤ δ * ρ ^ j) →
      (∀ j x y, ‖x‖ ≤ r * ρ ^ j → ‖y‖ ≤ r * ρ ^ j →
        ‖shadowingDefect B L p j x - shadowingDefect B L p j y‖ ≤ (η : ℝ) * ‖x - y‖) →
      ∃ z : ℕ → E, (∀ j, z (j + 1) = B j (z j)) ∧
        (∀ j, ‖z j - p‖ ≤ r * ρ ^ j)

end RestartedCG