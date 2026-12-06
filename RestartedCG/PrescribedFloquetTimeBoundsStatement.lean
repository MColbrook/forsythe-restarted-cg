module

public import RestartedCG.SupplementDyadicStatement
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Field.Periodic

@[expose] public section


open Set NormedSpace

namespace ForsytheCG

/-- The real Floquet factor and its inverse are periodic. Their
derivatives satisfy the time bounds used in the S.7 recurrence. -/
def PrescribedFloquetTimeBounds : Prop :=
  ∀ (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R],
    ∀ (X Y A A₁ : ℝ → R) (B : R) (T : ℝ),
      let E := fun t : ℝ ↦ exp (t • B)
      let P := fun t : ℝ ↦ X t * E (-t)
      let Q := fun t : ℝ ↦ E t * Y t
      let P₁ := fun t ↦ A t * P t - P t * B
      let Q₁ := fun t ↦ B * Q t - Q t * A t
      let P₂ := fun t ↦ A₁ t * P t + A t * P₁ t - P₁ t * B
      let Q₂ := fun t ↦ B * Q₁ t - Q₁ t * A t - Q t * A₁ t
      0 < T → X 0 = 1 → X T = E T → Function.Periodic A T →
      (∀ t, X t * Y t = 1 ∧ Y t * X t = 1) →
      (∀ t, HasDerivAt X (A t * X t) t) →
      (∀ t, HasDerivAt Y (-(Y t * A t)) t) →
      (∀ t, HasDerivAt A (A₁ t) t) →
      (∀ t ∈ Icc (0 : ℝ) T, ‖X t‖ + ‖Y t‖ ≤ supplementDyadic 18100010) →
      (∀ t ∈ Icc (0 : ℝ) T,
        ‖E t‖ ≤ supplementDyadic 18200010 ∧ ‖E (-t)‖ ≤ supplementDyadic 18200010) →
      ‖B‖ ≤ supplementDyadic 18200000 →
      (∀ t, ‖A t‖ ≤ supplementDyadic 3000000 ∧ ‖A₁ t‖ ≤ supplementDyadic 6000000) →
      Function.Periodic P T ∧ Function.Periodic Q T ∧
      (∀ t, P t * Q t = 1 ∧ Q t * P t = 1 ∧ X t = P t * E t) ∧
      (∀ t, HasDerivAt P (P₁ t) t ∧ HasDerivAt Q (Q₁ t) t ∧
        HasDerivAt P₁ (P₂ t) t ∧ HasDerivAt Q₁ (Q₂ t) t) ∧
      (∀ t, ‖P t‖ < supplementDyadic 36300021 ∧ ‖Q t‖ < supplementDyadic 36300021 ∧
        ‖P₁ t‖ < supplementDyadic 54500030 ∧ ‖Q₁ t‖ < supplementDyadic 54500030 ∧
        ‖P₂ t‖ < supplementDyadic 72700050 ∧ ‖Q₂ t‖ < supplementDyadic 72700050 ∧
        ‖P t‖ + ‖Q t‖ + ‖P₁ t‖ + ‖P₂ t‖ < supplementDyadic 80000000) ∧
      (∀ t u : ℝ, 0 ≤ u →
        ‖P (t + u) - P t‖ ≤ supplementDyadic 80000000 * u ∧
        ‖P (t + u) - P t - u • P₁ t‖ ≤ supplementDyadic 80000000 * u ^ 2)

end ForsytheCG
