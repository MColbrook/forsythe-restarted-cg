module

public import RestartedCG.UniformEulerShadowingStatement
public import RestartedCG.PeriodicMapLocalEstimatesStatement

@[expose] public section


namespace ForsytheCG

/-- Periodic shadowing with the decay exponent and error constant uniform
in the initial phase for each sufficiently large starting index. -/
def UniformPeriodicShadowing : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (U : Set E) (G : E → E) (γ : ℝ → E) (T : ℝ) (F : ℕ → E → E),
      IsOpen U → ContDiffOn ℝ 3 G U → 0 < T → Function.Periodic γ T →
      (∀ t, γ t ∈ U ∧ HasDerivAt γ (G (γ t)) t) → periodicEulerConsistency U G F →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
        ∀ φ : ℝ, ∃ z : ℕ → E, ∀ n ≥ N,
          z n ∈ U ∧ z (n + 1) = F n (z n) ∧
          ‖z n - γ (Real.log ((n : ℝ) / N) + φ)‖ ≤ C * (n : ℝ) ^ (-η)

end ForsytheCG
