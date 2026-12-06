module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- The inverse-power polynomial used for the local inverse branches. The quadratic coefficient is
n(n+1)/2. -/
def UnipotentInversePowers : Prop :=
  ∀ (R : Type) [Ring R], ∀ N : R, N ^ 3 = 0 →
    let inverse := 1 - N + N ^ 2
    inverse * (1 + N) = 1 ∧ (1 + N) * inverse = 1 ∧
      ∀ n : ℕ, ∃ c : ℕ, 2 * c = n * (n + 1) ∧
        inverse ^ n = 1 - (n : R) * N + (c : R) * N ^ 2

/-- Norm bound and block length for the inverse of a unipotent return derivative. -/
def UnipotentInverseNormBound : Prop :=
  ∀ (R : Type) [NormedRing R] [NormOneClass R], ∀ N : R, N ^ 3 = 0 →
    ∀ n : ℕ,
      ‖(1 - N + N ^ 2) ^ n‖ ≤ 1 + (n : ℝ) * ‖N‖ +
        ((n : ℝ) * (n + 1) / 2) * ‖N‖ ^ 2

def InverseBlockLength : Prop :=
  ∀ (C θ : ℝ), 0 ≤ θ → θ < 1 →
    ∃ n : ℕ, 1 ≤ n ∧
      (2 * (1 + (n : ℝ) * C + ((n : ℝ) * (n + 1) / 2) * C ^ 2)) *
        θ ^ n < 1

end ForsytheCG
