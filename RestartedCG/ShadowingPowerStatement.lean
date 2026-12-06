module

public import RestartedCG.ShadowingGreenStatement

@[expose] public section


namespace RestartedCG

/-- The exponential bounds on the stable forward powers and on the
unstable backward powers imply the weighted estimates for the Green series. -/
def shadowingPowerStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (L P Q U : E →L[ℝ] E) (f : ℕ → E) (ρ θ C B : ℝ),
      0 < ρ → 0 ≤ θ → 0 ≤ C → 0 ≤ B →
      (∀ i, ‖f i‖ ≤ B * ρ ^ i) →
      (∀ (i : ℕ) x, ‖(L ^ i) (P x)‖ ≤ C * ρ * (ρ * θ) ^ i * ‖x‖) →
      (∀ (i : ℕ) x, ‖(U ^ (i + 1)) (Q x)‖ ≤ C * (θ / ρ) ^ i * ‖x‖) →
      (∀ j i : ℕ, i < j →
        ‖(L ^ (j - 1 - i)) (P (f i))‖ ≤ (C * B) * ρ ^ j * θ ^ (j - 1 - i)) ∧
      (∀ j i : ℕ, ‖shadowingBackwardTerm U Q f j i‖ ≤ (C * B) * ρ ^ j * θ ^ i)

end RestartedCG
