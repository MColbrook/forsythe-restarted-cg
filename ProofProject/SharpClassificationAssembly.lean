module

public import ProofProject.Definitions

@[expose] public section


/-!
# Assembly of the sharp Forsythe classification

The eventual negative construction is diagonal, while the separately
configured counterexample theorem forgets that extra property.  This file
packages that forgetful step and the final arithmetic case split, so the
solution module need not duplicate either argument.
-/

namespace ProofProject

noncomputable section

/-- A diagonal counterexample is, after forgetting diagonality, a
counterexample in the sense used by the separately configured negative
theorem. -/
theorem hasForsytheCounterexample_of_hasDiagonal
    {s : ℕ} (h : HasDiagonalForsytheCounterexample s) :
    HasForsytheCounterexample s := by
  rcases h with
    ⟨A, b, x₀, x, _hdiag, hpos, htrajectory, hnever, hnonconvergent⟩
  exact ⟨A, b, x₀, x, hpos, htrajectory, hnever, hnonconvergent⟩

/-- One uniform diagonal construction supplies the configured weaker
counterexample declaration for every restart length at least four. -/
theorem counterexamples_restartLengthAtLeastFour_of_diagonal
    (hdiag : ∀ s : ℕ, 4 ≤ s → HasDiagonalForsytheCounterexample s) :
    ∀ s : ℕ, 4 ≤ s → HasForsytheCounterexample s := by
  intro s hs
  exact hasForsytheCounterexample_of_hasDiagonal (hdiag s hs)

/-- Final logical assembly: the positive results at two and three and one
uniform diagonal negative construction are exactly the two halves of the
specified sharp-classification statement. -/
theorem forsytheSharpClassification_of_baseCases_and_diagonalCounterexamples
    (hTwo : ForsytheConvergenceAt 2)
    (hThree : ForsytheConvergenceAt 3)
    (hdiag : ∀ s : ℕ, 4 ≤ s → HasDiagonalForsytheCounterexample s) :
    ∀ s : ℕ, 2 ≤ s →
      ((s = 2 ∨ s = 3) → ForsytheConvergenceAt s) ∧
      (4 ≤ s → HasDiagonalForsytheCounterexample s) := by
  intro s _hs
  constructor
  · rintro (rfl | rfl)
    · exact hTwo
    · exact hThree
  · exact hdiag s

end

end ProofProject
