module

public import Mathlib

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- Uniform error between the harmonic time across a finite block and the
logarithmic time. The upper error is smaller than the initial step. -/
def HarmonicClockError : Prop :=
  ∀ N n : ℕ, 0 < N → N ≤ n →
    0 ≤ (∑ k ∈ Finset.Ico N n, (k : ℝ)⁻¹) - Real.log ((n : ℝ) / N) ∧
      (∑ k ∈ Finset.Ico N n, (k : ℝ)⁻¹) - Real.log ((n : ℝ) / N) ≤
        (N : ℝ)⁻¹ - (n : ℝ)⁻¹

/-- The error in taking integer boundaries for a logarithmic time mesh. -/
def GeometricBoundaryError : Prop :=
  ∀ (N j : ℕ) (T : ℝ), 0 < N → 0 < T →
    let n := ⌊(N : ℝ) * Real.exp ((j : ℝ) * T)⌋₊
    0 ≤ (j : ℝ) * T - Real.log ((n : ℝ) / N) ∧
      (j : ℝ) * T - Real.log ((n : ℝ) / N) ≤ (n : ℝ)⁻¹

end ForsytheCG
