module

public import ProofProject.RestartFourAlgebraicDataBase

@[expose] public section


open Polynomial

namespace ForsytheCG

open ProofProject

/-- Coarse rational enclosures inside the actual certified node boxes
that give substantially smaller lift bounds than a uniform radius. -/
def PrescribedCoreLiftBoxes : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    ∀ q ∈ restartFourQInterval, ∀ a ∈ restartFourAlphaInterval,
      |(restartFourDelta d q).eval a| ≤ (2 : ℝ) ^ 8 ∧
      (∀ j : Fin 6, (1 : ℝ) / 8 ≤ |restartFourCoreRoot d q j - a|) ∧
      (∀ i : Fin 4, |(restartFourDelta d q).eval (restartFourPRoot i)| ≤ (2 : ℝ) ^ 12)

end ForsytheCG
