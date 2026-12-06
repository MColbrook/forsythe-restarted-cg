module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- The geometric error bound through each period block, including its integer endpoints, with one
constant for all indices in the block. -/
def GeometricBlockDecay : Prop :=
  ∀ (N j n : ℕ) (T ρ : ℝ), 2 ≤ N → 0 < T → Real.exp (-T) < ρ → ρ < 1 →
    let m := ⌊(N : ℝ) * Real.exp ((j : ℝ) * T)⌋₊
    let m' := ⌊(N : ℝ) * Real.exp ((j + 1 : ℕ) * T)⌋₊
    m ≤ n → n ≤ m' →
    let η := -Real.log ρ / T
    0 < η ∧
      ρ ^ j + (m : ℝ)⁻¹ ≤
        (1 + 2 / (N : ℝ)) * ((N : ℝ) * Real.exp T) ^ η * (n : ℝ) ^ (-η)

end ForsytheCG
