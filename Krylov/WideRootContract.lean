module
public import RestartedCG.QuarticExampleDataStatement

@[expose] public section
noncomputable section
namespace ForsytheKrylov.WideRootContract
open Polynomial ForsytheCG ProofProject

/-- Each interval contains one simple root in its interior. The two end values have opposite
signs, and the eight roots give a complete factorization. -/
def Sheet (P : ℝ[X]) (lo hi : Fin 8 → ℝ) : Prop :=
  (∀ i, P.eval (lo i) * P.eval (hi i) < 0) ∧
  ∃ r : Fin 8 → ℝ, StrictMono r ∧ P = ∏ i, (X - C (r i)) ∧
    ∀ i, r i ∈ Set.Ioo (lo i) (hi i) ∧ P.eval (r i) = 0 ∧
      (1 / 4 : ℝ)^7 < |P.derivative.eval (r i)| ∧
      ∀ x ∈ Set.Icc (lo i) (hi i), P.eval x = 0 → x = r i

/-- The full closed parameter interval and all sixteen boxes in (S.3.3a).
The last two inequalities concern the interval endpoints themselves. -/
def WideRootIsolation : Prop :=
  (∀ q ∈ Set.Icc (-1858 / 1000 : ℝ) (-1851 / 1000),
    Sheet (restartFourFminus q) prescribedMinusLower prescribedMinusUpper ∧
    Sheet (restartFourFplus q) prescribedPlusLower prescribedPlusUpper) ∧
  (∀ i j : Fin 6, i < j →
    prescribedMinusUpper (restartFourCoreIndex i) + 1 < prescribedMinusLower (restartFourCoreIndex j)) ∧
  ∀ i j : Fin 8, i ≠ j →
    prescribedSelectedUpper i + 1/2048 < prescribedSelectedLower j ∨
      prescribedSelectedUpper j + 1/2048 < prescribedSelectedLower i

end ForsytheKrylov.WideRootContract
