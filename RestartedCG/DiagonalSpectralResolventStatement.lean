module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- The exact resolvent and distance bound for a finite decomposition
into eigenspace projections. -/
def DiagonalSpectralResolvent : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A], ∀ (ι : Type) [Fintype ι],
    ∀ (L : A) (P : ι → A) (eig : ι → ℂ) (z : ℂ) (C δ : ℝ),
      let R := ∑ i, (z-eig i)⁻¹ • P i
      0 ≤ C → 0 < δ → (∑ i, P i) = 1 →
      (∀ i, L * P i = eig i • P i ∧ P i * L = eig i • P i) →
      (∀ i, ‖P i‖ ≤ C) → (∀ i, δ ≤ ‖z-eig i‖) →
      (z • (1 : A) - L) * R = 1 ∧ R * (z • (1 : A) - L) = 1 ∧
      ‖R‖ ≤ (Fintype.card ι : ℝ) * C / δ

end ForsytheCG
