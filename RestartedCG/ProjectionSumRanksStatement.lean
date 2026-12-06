module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- Pairwise annihilating idempotents have additive range dimension. -/
def ProjectionSumRanks : Prop :=
  ∀ (K E ι : Type) [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype ι],
  ∀ P : ι → E →ₗ[K] E,
    (∀ i, P i * P i = P i) →
    (∀ i j, i ≠ j → P i * P j = 0) →
    Module.finrank K ((∑ i, P i).range) =
      ∑ i, Module.finrank K (P i).range

end ForsytheCG
