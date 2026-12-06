module

public import Mathlib

@[expose] public section


open Set
open scoped NNReal

namespace RestartedCG

/-- A smooth map into finitely many coordinates near a compact set can
be replaced by a globally Lipschitz map agreeing on an open neighbourhood. -/
def LipschitzExtensionNearCompact.{u,v} : Prop :=
  ∀ {ι : Type u} [Fintype ι] (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (f : E → ι → ℝ) (P : Set E),
    IsCompact P → (∀ p ∈ P, ContDiffAt ℝ 1 f p) →
    ∃ (U : Set E) (L : NNReal) (g : E → ι → ℝ),
      IsOpen U ∧ P ⊆ U ∧ LipschitzWith L g ∧ EqOn f g U

end RestartedCG
