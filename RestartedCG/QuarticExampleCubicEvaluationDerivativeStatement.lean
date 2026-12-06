module

public import Mathlib

@[expose] public section


open Polynomial

namespace ForsytheCG

/-- Evaluation on |x| ≤ 5 of a cubic perturbation and its derivative,
from independent bounds on the four polynomial coefficients. -/
def PrescribedCubicEvaluationDerivative : Prop :=
  ∀ (p : ℝ → ℝ[X]) (a x B D : ℝ),
    (∀ b, (p b).natDegree ≤ 3) → |x| ≤ 5 → 0 ≤ B → 0 ≤ D →
    (∀ j : Fin 4, |(p a).coeff (j : ℕ)| ≤ B) →
    (∀ j : Fin 4, ∃ v : ℝ, HasDerivAt (fun b ↦ (p b).coeff (j : ℕ)) v a ∧ |v| ≤ D) →
    |(p a).eval x| ≤ 512 * B ∧
    ∃ w : ℝ, HasDerivAt (fun b ↦ (p b).eval x) w a ∧ |w| ≤ 512 * D

end ForsytheCG
