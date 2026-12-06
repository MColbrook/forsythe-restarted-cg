module

public import ProofProject.RestartTwoConvergence
public import ProofProject.RestartThreeConvergence
public import ProofProject.RestartFourAlgebraicHopfCertificateCertified
public import ProofProject.RestartAtLeastFourFinal
public import ProofProject.SharpClassificationAssembly
public import RestartedCG.TheorySolution
public import RestartedCG.SpectralDynamicsSolution
public import RestartedCG.LiteralSolution
public import RestartedCG.GenericReturnSolution
public import RestartedCG.PrescribedConfigurationSolution
public import RestartedCG.FinalPropositionSolution

@[expose] public section


/- Classification of restarted CG and the algebraic Hopf certificate. -/
namespace ForsytheCG

open ProofProject

/-- Classification of the parity limits of restarted CG for restart length at least two. -/
theorem classification : ∀ s : ℕ, 2 ≤ s →
      ((s = 2 ∨ s = 3) → ForsytheConvergenceAt s) ∧
      (4 ≤ s → HasDiagonalForsytheCounterexample s) :=
  forsytheSharpClassification_of_baseCases_and_diagonalCounterexamples
    restartTwo_forsytheConvergence restartThree_forsytheConvergence
    diagonalCounterexamples_restartLengthAtLeastFour_proved

/-- The normalised residuals converge on each parity at restart length two. -/
theorem convergenceTwo : ForsytheConvergenceAt 2 :=
  restartTwo_forsytheConvergence

/-- The normalised residuals converge on each parity at restart length three. -/
theorem convergenceThree : ForsytheConvergenceAt 3 :=
  restartThree_forsytheConvergence

/-- Positive diagonal counterexamples at every restart length at least four. -/
theorem diagonalCounterexamples : ∀ s : ℕ, 4 ≤ s → HasDiagonalForsytheCounterexample s :=
  diagonalCounterexamples_restartLengthAtLeastFour_proved

/-- The algebraic Hopf certificate for restart length four. -/
theorem quarticAlgebraicCertificate : RestartFourAlgebraicHopfCertificate :=
  restartFourAlgebraicHopfCertificate_certified

end ForsytheCG
