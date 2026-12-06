module

public import ProofProject.Definitions
public import RestartedCG.TheoryChallenge
public import RestartedCG.SpectralDynamicsChallenge
public import RestartedCG.LiteralChallenge
public import RestartedCG.GenericReturnChallenge
public import RestartedCG.PrescribedConfigurationChallenge
public import RestartedCG.FinalPropositionChallenge

@[expose] public section


/- Comparator checks these declarations against AllSolution in a separate environment. -/
/- Classification of restarted CG and the algebraic Hopf certificate. -/
namespace ForsytheCG

open ProofProject

/-- Classification of the parity limits of restarted CG for restart length at least two. -/
theorem classification : ∀ s : ℕ, 2 ≤ s →
      ((s = 2 ∨ s = 3) → ForsytheConvergenceAt s) ∧
      (4 ≤ s → HasDiagonalForsytheCounterexample s) := by
  sorry

/-- The normalised residuals converge on each parity at restart length two. -/
theorem convergenceTwo : ForsytheConvergenceAt 2 := by
  sorry

/-- The normalised residuals converge on each parity at restart length three. -/
theorem convergenceThree : ForsytheConvergenceAt 3 := by
  sorry

/-- Positive diagonal counterexamples at every restart length at least four. -/
theorem diagonalCounterexamples : ∀ s : ℕ, 4 ≤ s → HasDiagonalForsytheCounterexample s := by
  sorry

/-- The algebraic Hopf certificate for restart length four. -/
theorem quarticAlgebraicCertificate : RestartFourAlgebraicHopfCertificate := by
  sorry

end ForsytheCG
