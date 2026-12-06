module

public import RestartedCG.PeriodicEulerBlockEstimatesStatement

@[expose] public section


namespace ForsytheCG

/-- Uniform estimates for harmonic step lengths within a block whose
integer boundaries are obtained by rounding a logarithmic period mesh. -/
def HarmonicPeriodBlockEstimates : Prop :=
  ∀ (N : ℕ) (T ρ : ℝ), 2 ≤ N → 0 < T → Real.exp (-T) < ρ → ρ < 1 →
    1 ≤ (N : ℝ) * (Real.exp T - 1) →
    let b := fun j : ℕ ↦ ⌊(N : ℝ) * Real.exp ((j : ℝ) * T)⌋₊
    ∀ j : ℕ,
      let m := b j
      let l := b (j + 1) - m
      let h := fun i : ℕ ↦ ((m + i : ℕ) : ℝ)⁻¹
      N ≤ m ∧
      (0 ≤ (m : ℝ)⁻¹ ∧ (m : ℝ)⁻¹ ≤ 1) ∧
      (m : ℝ)⁻¹ ≤ (2 / (N : ℝ)) * ρ ^ j ∧
      (∀ i, 0 ≤ h i ∧ h i ≤ (m : ℝ)⁻¹) ∧
      (∀ i ≤ l, |eulerBlockTime h i - Real.log (((m + i : ℕ) : ℝ) / m)| ≤ (m : ℝ)⁻¹) ∧
      eulerBlockTime h l ≤ T + 1 ∧
      |eulerBlockTime h l - T| ≤ 2 * (m : ℝ)⁻¹

end ForsytheCG
