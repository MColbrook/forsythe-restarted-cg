module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- Changing from the local logarithmic clock in a period block to the
prescribed global phase changes a Lipschitz periodic profile by at most
its Lipschitz constant times the reciprocal of the block start. -/
def PeriodicPhaseRounding : Prop :=
  ∀ (E : Type) [MetricSpace E],
    ∀ (γ : ℝ → E) (T φ : ℝ) (K : NNReal) (N j n : ℕ),
      0 < T → 0 < N → 0 < n → Function.Periodic γ T → LipschitzWith K γ →
      let m := ⌊(N : ℝ) * Real.exp ((j : ℝ) * T)⌋₊
      dist (γ (Real.log ((n : ℝ) / m) + φ)) (γ (Real.log ((n : ℝ) / N) + φ)) ≤
        K * (m : ℝ)⁻¹

end ForsytheCG
