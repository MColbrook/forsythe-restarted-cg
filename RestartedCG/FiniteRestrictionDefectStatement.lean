module

public import Mathlib

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

/-- The ℓ¹ distance on finite arrays of real weights. -/
def weightDistance {ι : Type*} [Fintype ι] (v w : ι → ℝ) : ℝ :=
  ∑ i, |v i - w i|

/-- Normalising the retained weights gives a geometrically approximate
orbit of the full map embedded in the retained face. The radius and
Lipschitz hypotheses of the local analysis enter only through comparisons
between the full and renormalised vectors. -/
def FiniteRestrictionDefect.{u} : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι],
    ∀ (S : Finset ι) (F : (ι → ℝ) → (ι → ℝ)) (w : ℕ → ι → ℝ) (C L θ : ℝ),
      0 ≤ C → 0 ≤ L → 0 ≤ θ →
      (∀ n i, 0 ≤ w n i) → (∀ n, (∑ i, w n i) = 1) →
      (∀ n, w (n + 1) = F (w n)) →
      let m := fun n ↦ ∑ i ∈ S, w n i
      let v := fun n i ↦ if i ∈ S then w n i / m n else 0
      (∀ n, 0 < m n ∧ 1 - m n ≤ C * θ ^ n) →
      (∀ n, weightDistance (F (w n)) (F (v n)) ≤ L * weightDistance (w n) (v n)) →
      (∀ n i, 0 ≤ v n i) ∧ (∀ n, (∑ i, v n i) = 1) ∧
        (∀ n, ∀ i ∈ S, 0 < v n i ↔ 0 < w n i) ∧
        (∀ n, weightDistance (F (v n)) (v (n + 1)) ≤ 2 * C * (L + θ) * θ ^ n)

end ForsytheCG
