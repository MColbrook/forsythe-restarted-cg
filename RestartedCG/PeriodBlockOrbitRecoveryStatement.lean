module

public import RestartedCG.TimeIndexedOrbitStatement

@[expose] public section


namespace ForsytheCG

/-- Transfer of the phase and error bounds from period-block endpoints to all intermediate
compositions of the nonautonomous maps. -/
def PeriodBlockOrbitRecovery : Prop :=
  ∀ (E : Type) [MetricSpace E], ∀ (U : Set E) (γ : ℝ → E) (F : ℕ → E → E)
    (u : ℕ → E) (N : ℕ) (T ρ φ C : ℝ) (K : NNReal),
    2 ≤ N → 0 < T → 1 ≤ (N : ℝ) * (Real.exp T - 1) →
    Real.exp (-T) < ρ → ρ < 1 → 0 ≤ C →
    Function.Periodic γ T → LipschitzWith K γ →
    let b := fun j : ℕ ↦ ⌊(N : ℝ) * Real.exp ((j : ℝ) * T)⌋₊
    (∀ j, u (j + 1) = indexedComposition F (b j) (b (j + 1) - b j) (u j)) →
    (∀ j n, b j ≤ n → n < b (j + 1) →
      let w := indexedComposition F (b j) (n - b j) (u j)
      w ∈ U ∧ dist w (γ (Real.log ((n : ℝ) / b j) + φ)) ≤
        C * (ρ ^ j + (b j : ℝ)⁻¹)) →
    let η := -Real.log ρ / T
    0 < η ∧ ∃ z : ℕ → E, ∀ n ≥ N,
      z n ∈ U ∧ z (n + 1) = F n (z n) ∧
      dist (z n) (γ (Real.log ((n : ℝ) / N) + φ)) ≤
        (C + K) * ((1 + 2 / (N : ℝ)) * ((N : ℝ) * Real.exp T) ^ η * (n : ℝ) ^ (-η))

end ForsytheCG
