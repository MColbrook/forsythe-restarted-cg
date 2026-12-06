module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- Inverse branches and their error bounds determine a block orbit by backward iteration along
the tail. -/
def BackwardOrbitFromInverseBounds : Prop :=
  ∀ (E : Type) [MetricSpace E] [ProperSpace E],
    ∀ (G : E → E) (x : ℕ → E) (inv : ℕ → E → E) (L C ρ : ℝ),
      Continuous G → 0 ≤ L → 0 ≤ C → 0 < ρ → L * ρ < 1 →
      let A := L * C / (1 - L * ρ)
      (∀ n y, dist y (x (n + 1)) ≤ A * ρ ^ (n + 1) →
        G (inv n y) = y ∧
          dist (inv n y) (x n) ≤ L * (dist y (x (n + 1)) + C * ρ ^ n)) →
      ∃ z : E, ∀ n, dist (G^[n] z) (x n) ≤ A * ρ ^ n

end ForsytheCG
