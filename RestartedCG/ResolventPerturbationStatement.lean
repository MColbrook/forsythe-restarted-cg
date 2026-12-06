module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- Two-sided resolvent stability with the explicit Neumann bound. -/
def ResolventPerturbation : Prop :=
  ∀ (A : Type) [NormedRing A] [NormOneClass A] [CompleteSpace A],
    ∀ (L₀ R₀ E : A) (C : ℝ),
      0 ≤ C → L₀ * R₀ = 1 → R₀ * L₀ = 1 → ‖R₀‖ ≤ C → C * ‖E‖ ≤ 1/2 →
      ∃ R : A, (L₀ + E) * R = 1 ∧ R * (L₀ + E) = 1 ∧
        ‖R‖ ≤ 2 * C ∧ ‖R-R₀‖ ≤ 2 * C ^ 2 * ‖E‖

end ForsytheCG
