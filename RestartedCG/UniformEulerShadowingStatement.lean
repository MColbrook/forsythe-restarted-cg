module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- Shadowing for discrete maps with a uniform C¹ Euler remainder on a fixed open neighbourhood of
a periodic solution. -/
def GeneralPeriodicShadowing : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (U : Set E) (G : E → E) (γ : ℝ → E) (T : ℝ) (F : ℕ → E → E),
      IsOpen U →
      ContDiffOn ℝ 3 G U →
      0 < T → Function.Periodic γ T →
      (∀ t, γ t ∈ U ∧ HasDerivAt γ (G (γ t)) t) →
      (∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
        ContDiffOn ℝ 1 (F n) U ∧ ∀ x ∈ U,
          ‖F n x - (x + (n : ℝ)⁻¹ • G x)‖ ≤ C / (n : ℝ)^2 ∧
          ‖fderiv ℝ (F n) x -
            (ContinuousLinearMap.id ℝ E + (n : ℝ)⁻¹ • fderiv ℝ G x)‖ ≤ C / (n : ℝ)^2) →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ φ : ℝ,
        ∃ (z : ℕ → E) (η : ℝ), 0 < η ∧
          (∀ n ≥ N, z n ∈ U ∧ z (n + 1) = F n (z n)) ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∃ K ≥ N, ∀ n ≥ K,
            ‖z n - γ (Real.log ((n : ℝ) / (N : ℝ)) + φ)‖ ≤
              C * (n : ℝ) ^ (-η)

end ForsytheCG
